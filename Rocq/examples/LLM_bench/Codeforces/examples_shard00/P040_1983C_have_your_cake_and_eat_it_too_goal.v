From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ *  * i64; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
ALL (c: (@list Z)),
HoareFun ([ *  * i64; i32;  * i32], i32)%ctype
  (fun '((_ as v), ((_ as n), (_ as out))) =>
  (“ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )))
  (fun '((_ as v), ((_ as n), (_ as out))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (Spec a b c (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 ))
  (EX (result: (@list Z))  (raw_result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec a b c ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result ))))
  F.
End solver.
Module try_order.
Definition default : naive_C_Rules.Spec ([ *  * i64; i32; i64;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
ALL (c: (@list Z)),
ALL (ord: (@list Z)),
HoareFun ([ *  * i64; i32; i64;  * i32;  * i32], i32)%ctype
  (fun '((_ as v), ((_ as n), ((_ as need), ((_ as order), (_ as out))))) =>
  (“ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )))
  (fun '((_ as v), ((_ as n), ((_ as need), ((_ as order), (_ as out))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 ))
  (EX (result: (@list Z))  (raw_result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full out 6 raw_result ))))
  F.
End try_order.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module try_order.
Definition default : Assertion :=
  func_ptr_spec ( &( "try_order" ) ) Specs.try_order.default.
End try_order.
End FnPtrSpec.

(*----- Function try_order -----*)

Definition try_order_safety_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  ((( &( "pos" ) )) # Int  |->_)
  **  (IntArray.full ( &( "right" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_4 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_5 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_6 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_7 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_8 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  ((( &( "part" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "right" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_9 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part <= 2)) (PreH15 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition try_order_safety_wit_10 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part < 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  ((( &( "acc" ) )) # Int64  |->_)
  **  ((( &( "start" ) )) # Int  |-> pos)
  **  (IntArray.full order 3 ord )
  **  ((( &( "who" ) )) # Int  |-> (Znth part ord 0))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_11 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
).

Definition try_order_safety_wit_11_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
.

Definition try_order_safety_wit_11_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((INT64_MIN) <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
.

Definition try_order_safety_wit_12 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition try_order_safety_wit_13 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_14 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (acc: Z)  (PreH1 : (0 <= part)) (PreH2 : (part < 2)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (0 <= acc)) (PreH8 : (acc < need)) (PreH9 : (TryOrderSpec a b c ord (@None (@list Z)) )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> n)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_15 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition try_order_safety_wit_16 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_17 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (IntArray.full ( &( "right" ) ) 3 ((@replace_Znth Z) (who) (pos) (rights)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ ((part + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (part + 1 )) ”
.

Definition try_order_safety_wit_18 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (IntArray.full ( &( "right" ) ) 3 ((@replace_Znth Z) (who) (pos) (rights)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "part" ) )) # Int  |-> part)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_19 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part >= 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  ((( &( "who" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition try_order_safety_wit_20 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part >= 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  ((( &( "acc" ) )) # Int64  |->_)
  **  (IntArray.full order 3 ord )
  **  ((( &( "who" ) )) # Int  |-> (Znth 2 ord 0))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_21 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition try_order_safety_wit_22 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_23 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
).

Definition try_order_safety_wit_23_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= INT64_MAX) ”
.

Definition try_order_safety_wit_23_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((INT64_MIN) <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
.

Definition try_order_safety_wit_24 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (0 <= acc)) (PreH6 : (acc < need)) (PreH7 : (TryOrderSpec a b c ord (@None (@list Z)) )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_25 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition try_order_safety_wit_26 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_27 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition try_order_safety_wit_28 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH10 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition try_order_safety_wit_29 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition try_order_safety_wit_30 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition try_order_safety_wit_31 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition try_order_safety_wit_32 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition try_order_safety_wit_33 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition try_order_safety_wit_34 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_35 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z)))))) (((@cons Z) ((Znth i rights 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * i ) + 1 ) + 1 ) 6 )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition try_order_safety_wit_36 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z)))))) (((@cons Z) ((Znth i rights 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * i ) + 1 ) + 1 ) 6 )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_safety_wit_37 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_result: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH8 : (((@Zlength Z) (raw_result)) = 6)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "who" ) )) # Int  |-> who)
  **  ((( &( "acc" ) )) # Int64  |-> acc)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.full out 6 raw_result )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition try_order_entail_wit_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (IntArray.full ( &( "right" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@repeat_Z Z) (0) (3)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts: (@list Z))  (rights: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 0 0 lefts rights ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  TT && emp 
|--
  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 0 0 ((@repeat_Z Z) (0) (3)) ((@repeat_Z Z) (0) (3)) ) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (1 <= need) ”
  &&  emp
).

Definition try_order_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 0 0 ((@repeat_Z Z) (0) (3)) ((@repeat_Z Z) (0) (3)) )
.

Definition try_order_entail_wit_1_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (need <= 200000000000)
.

Definition try_order_entail_wit_1_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (CakeOrder ord )) (PreH10 : (((@Zlength Z) (ord)) = 3)),
  (1 <= need)
.

Definition try_order_entail_wit_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part < 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (IntArray.full order 3 ord )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ ((Znth part ord 0) = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= (Znth part ord 0)) ”
  &&  “ ((Znth part ord 0) < 3) ”
  &&  “ (pos = pos) ”
  &&  “ (0 = 0) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts_2 rights_2 ) ”
  &&  (Int64PtrArray2.missing_i v 3 (Znth part ord 0) row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + ((Znth part ord 0) * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) ((Znth part ord 0)) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part < 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
|--
  EX (row_ptr: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ ((Znth part ord 0) = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= (Znth part ord 0)) ”
  &&  “ ((Znth part ord 0) < 3) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights ) ”
  &&  (Int64PtrArray2.missing_i v 3 (Znth part ord 0) row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + ((Znth part ord 0) * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) ((Znth part ord 0)) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
).

Definition try_order_entail_wit_3 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr_2: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (start >= 0) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts_2 rights_2 ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (Int64PtrArray2.missing_i v 3 who row_ptr_2 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (Int64Array.full row_ptr_2 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  TT && emp 
|--
  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start start need 0 ) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ (start >= 0) ”
  &&  emp
).

Definition try_order_entail_wit_3_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start start need 0 )
.

Definition try_order_entail_wit_3_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (start <= n)
.

Definition try_order_entail_wit_3_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (0 <= start)
.

Definition try_order_entail_wit_3_split_goal_4 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (start <= n)
.

Definition try_order_entail_wit_3_split_goal_5 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (0 <= part)) (PreH14 : (part < 2)) (PreH15 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH16 : (0 <= who)) (PreH17 : (who < 3)) (PreH18 : (start = pos)) (PreH19 : (acc = 0)) (PreH20 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (start >= 0)
.

Definition try_order_entail_wit_4 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr_2: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (start >= 0) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= n) ”
  &&  “ (0 <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
  &&  “ ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts_2 rights_2 ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start (pos + 1 ) need (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) ) ”
  &&  (Int64PtrArray2.missing_i v 3 who row_ptr_2 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (Int64Array.full row_ptr_2 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  TT && emp 
|--
  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start (pos + 1 ) need (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) ) ”
  &&  “ ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000) ”
  &&  “ (0 <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
  &&  emp
).

Definition try_order_entail_wit_4_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start (pos + 1 ) need (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) )
.

Definition try_order_entail_wit_4_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  ((acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000)
.

Definition try_order_entail_wit_4_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (0 <= (acc + (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
.

Definition try_order_entail_wit_5_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (pos >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part < 2)) (PreH16 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (start >= 0)) (PreH20 : (start <= n)) (PreH21 : (0 <= pos)) (PreH22 : (pos <= n)) (PreH23 : (0 <= acc)) (PreH24 : (acc <= 200000000000)) (PreH25 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH26 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ ((acc < need) -> (pos >= n)) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts_2 rights_2 ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (pos >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part < 2)) (PreH16 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (start >= 0)) (PreH20 : (start <= n)) (PreH21 : (0 <= pos)) (PreH22 : (pos <= n)) (PreH23 : (0 <= acc)) (PreH24 : (acc <= 200000000000)) (PreH25 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH26 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
).

Definition try_order_entail_wit_5_1_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (pos >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part < 2)) (PreH16 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (start >= 0)) (PreH20 : (start <= n)) (PreH21 : (0 <= pos)) (PreH22 : (pos <= n)) (PreH23 : (0 <= acc)) (PreH24 : (acc <= 200000000000)) (PreH25 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH26 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
.

Definition try_order_entail_wit_5_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ ((acc < need) -> (pos >= n)) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts_2 rights_2 ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  “ (start <= pos) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
).

Definition try_order_entail_wit_5_2_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  “ (start <= pos) ”
.

Definition try_order_entail_wit_5_2_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
.

Definition try_order_entail_wit_6 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  ((( &( "pos" ) )) # Int  |-> pos)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc < need) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  ((( &( "pos" ) )) # Int  |-> n)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  TT && emp 
|--
  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  “ (0 <= acc) ”
  &&  emp
).

Definition try_order_entail_wit_6_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (TryOrderSpec a b c ord (@None (@list Z)) )
.

Definition try_order_entail_wit_6_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (0 <= acc)
.

Definition try_order_entail_wit_7 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (IntArray.full ( &( "right" ) ) 3 ((@replace_Znth Z) (who) (pos) (rights)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= (part + 1 )) ”
  &&  “ ((part + 1 ) <= 2) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need (part + 1 ) pos lefts_2 rights_2 ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  TT && emp 
|--
  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need (part + 1 ) pos ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) ((@replace_Znth Z) (who) (pos) (rights)) ) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (1 <= need) ”
  &&  emp
).

Definition try_order_entail_wit_7_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need (part + 1 ) pos ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) ((@replace_Znth Z) (who) (pos) (rights)) )
.

Definition try_order_entail_wit_7_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (need <= 200000000000)
.

Definition try_order_entail_wit_7_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (1 <= need)
.

Definition try_order_entail_wit_8 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part >= 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (IntArray.full order 3 ord )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ ((Znth 2 ord 0) = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= (Znth 2 ord 0)) ”
  &&  “ ((Znth 2 ord 0) < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 = 0) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts_2 rights_2 ) ”
  &&  (Int64PtrArray2.missing_i v 3 (Znth 2 ord 0) row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + ((Znth 2 ord 0) * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) ((Znth 2 ord 0)) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part >= 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
|--
  EX (row_ptr: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ ((Znth 2 ord 0) = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= (Znth 2 ord 0)) ”
  &&  “ ((Znth 2 ord 0) < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights ) ”
  &&  (Int64PtrArray2.missing_i v 3 (Znth 2 ord 0) row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + ((Znth 2 ord 0) * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) ((Znth 2 ord 0)) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
).

Definition try_order_entail_wit_9 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH14 : (0 <= who)) (PreH15 : (who < 3)) (PreH16 : (0 <= pos)) (PreH17 : (pos <= n)) (PreH18 : (acc = 0)) (PreH19 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr_2: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts_2 rights_2 ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos pos acc ) ”
  &&  (Int64PtrArray2.missing_i v 3 who row_ptr_2 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (Int64Array.full row_ptr_2 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH14 : (0 <= who)) (PreH15 : (who < 3)) (PreH16 : (0 <= pos)) (PreH17 : (pos <= n)) (PreH18 : (acc = 0)) (PreH19 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )),
  TT && emp 
|--
  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos pos 0 ) ”
  &&  emp
).

Definition try_order_entail_wit_9_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (acc: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (CakeOrder ord )) (PreH12 : (((@Zlength Z) (ord)) = 3)) (PreH13 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH14 : (0 <= who)) (PreH15 : (who < 3)) (PreH16 : (0 <= pos)) (PreH17 : (pos <= n)) (PreH18 : (acc = 0)) (PreH19 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )),
  (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos pos 0 )
.

Definition try_order_entail_wit_10 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (row_ptr_2: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
  &&  “ ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts_2 rights_2 ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos (i + 1 ) (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) ) ”
  &&  (Int64PtrArray2.missing_i v 3 who row_ptr_2 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (Int64Array.full row_ptr_2 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  TT && emp 
|--
  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos (i + 1 ) (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) ) ”
  &&  “ ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000) ”
  &&  “ (0 <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) )) ”
  &&  emp
).

Definition try_order_entail_wit_10_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos (i + 1 ) (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) )
.

Definition try_order_entail_wit_10_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  ((acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ) <= 200000000000)
.

Definition try_order_entail_wit_10_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (0 <= (acc + (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0) ))
.

Definition try_order_entail_wit_11 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts_2 rights_2 ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
).

Definition try_order_entail_wit_11_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc ) ”
.

Definition try_order_entail_wit_11_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
|--
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
.

Definition try_order_entail_wit_12 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc < need) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  TT && emp 
|--
  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  emp
).

Definition try_order_entail_wit_12_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (TryOrderSpec a b c ord (@None (@list Z)) )
.

Definition try_order_entail_wit_13 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (IntArray.full ( &( "right" ) ) 3 ((@replace_Znth Z) (who) (n) (rights)) )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((pos + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts_2) (rights_2)))) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.undef_full out 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  TT && emp 
|--
  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (((@replace_Znth Z) (who) ((pos + 1 )) (lefts))) (((@replace_Znth Z) (who) (n) (rights)))))) ) ”
  &&  emp
).

Definition try_order_entail_wit_13_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (((@replace_Znth Z) (who) ((pos + 1 )) (lefts))) (((@replace_Znth Z) (who) (n) (rights)))))) )
.

Definition try_order_entail_wit_14 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (raw_prefix: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * 0 )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts_2) (rights_2)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * 0 ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts_2) (rights_2)) 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.seg out 0 (2 * 0 ) raw_prefix )
  **  (IntArray.undef_seg out (2 * 0 ) 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  EX (raw_prefix: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * 0 )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * 0 ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.seg out 0 (2 * 0 ) raw_prefix )
  **  (IntArray.undef_seg out (2 * 0 ) 6 )
).

Definition try_order_entail_wit_15 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z)))))) (((@cons Z) ((Znth i rights 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * i ) + 1 ) + 1 ) 6 )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (raw_prefix_2: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix_2)) = (2 * (i + 1 ) )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts_2) (rights_2)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * (i + 1 ) ))) -> ((Znth j raw_prefix_2 0) = ((Znth j (OutputBounds (lefts_2) (rights_2)) 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.seg out 0 (2 * (i + 1 ) ) raw_prefix_2 )
  **  (IntArray.undef_seg out (2 * (i + 1 ) ) 6 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z)))))) (((@cons Z) ((Znth i rights 0)) ((@nil Z))))) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
|--
  EX (raw_prefix_2: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix_2)) = (2 * (i + 1 ) )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * (i + 1 ) ))) -> ((Znth j raw_prefix_2 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.seg out 0 (2 * (i + 1 ) ) raw_prefix_2 )
).

Definition try_order_entail_wit_16 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  EX (lefts_2: (@list Z))  (rights_2: (@list Z))  (raw_result: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts_2) (rights_2)))) ) ”
  &&  “ (((@Zlength Z) (raw_result)) = 6) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j (OutputBounds (lefts_2) (rights_2)) 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts_2 )
  **  (IntArray.full ( &( "right" ) ) 3 rights_2 )
  **  (IntArray.full out 6 raw_result )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  emp
).

Definition try_order_entail_wit_16_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))
.

Definition try_order_return_wit_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_result: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH8 : (((@Zlength Z) (raw_result)) = 6)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full out 6 raw_result )
|--
  EX (result: (@list Z))  (raw_result_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result_2 0) = ((Znth i result 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full out 6 raw_result_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (n: Z) (need: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_result: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (need <= acc)) (PreH6 : (acc <= 200000000000)) (PreH7 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH8 : (((@Zlength Z) (raw_result)) = 6)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  TT && emp 
|--
  EX (result: (@list Z)) ,
  “ (TryOrderSpec a b c ord ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  emp
).

Definition try_order_return_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (0 <= pos)) (PreH2 : (pos <= n)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (0 <= acc)) (PreH6 : (acc < need)) (PreH7 : (TryOrderSpec a b c ord (@None (@list Z)) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 = 0) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_return_wit_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (part: Z) (who: Z) (start: Z) (acc: Z)  (PreH1 : (0 <= part)) (PreH2 : (part < 2)) (PreH3 : (0 <= who)) (PreH4 : (who < 3)) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (0 <= acc)) (PreH8 : (acc < need)) (PreH9 : (TryOrderSpec a b c ord (@None (@list Z)) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 = 0) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part < 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (part < 2) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part <= 2) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights ) ”
  &&  (((order + (part * sizeof(INT)))) # Int  |-> (Znth part ord 0))
  **  (IntArray.missing_i order part 0 3 ord )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc < need)) (PreH2 : (pos < n)) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (CakeOrder ord )) (PreH14 : (((@Zlength Z) (ord)) = 3)) (PreH15 : (0 <= part)) (PreH16 : (part < 2)) (PreH17 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH18 : (0 <= who)) (PreH19 : (who < 3)) (PreH20 : (start >= 0)) (PreH21 : (start <= n)) (PreH22 : (0 <= pos)) (PreH23 : (pos <= n)) (PreH24 : (0 <= acc)) (PreH25 : (acc <= 200000000000)) (PreH26 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH27 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (acc < need) ”
  &&  “ (pos < n) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (start >= 0) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (((row_ptr + (pos * sizeof(INT64)))) # Int64  |-> (Znth pos ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0))
  **  (Int64Array.missing_i row_ptr pos 0 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (acc >= need) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ ((acc < need) -> (pos >= n)) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (((( &( "left" ) ) + (who * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "left" ) ) who 0 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_4 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (who: Z) (start: Z) (pos: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (CakeOrder ord )) (PreH11 : (((@Zlength Z) (ord)) = 3)) (PreH12 : (0 <= part)) (PreH13 : (part < 2)) (PreH14 : (who = ((@Znth Z) (part) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= start)) (PreH18 : (start <= pos)) (PreH19 : (pos <= n)) (PreH20 : ((acc < need) -> (pos >= n))) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights )) (PreH22 : (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc )),
  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (acc >= need) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part < 2) ”
  &&  “ (who = ((@Znth Z) (part) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ ((acc < need) -> (pos >= n)) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part start lefts rights ) ”
  &&  “ (SearchPrefixState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who start pos need acc ) ”
  &&  (((( &( "right" ) ) + (who * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "right" ) ) who 0 3 rights )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((start + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_5 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (part: Z) (pos: Z)  (PreH1 : (part >= 2)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= part)) (PreH15 : (part <= 2)) (PreH16 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (part >= 2) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= part) ”
  &&  “ (part <= 2) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need part pos lefts rights ) ”
  &&  (((order + (2 * sizeof(INT)))) # Int  |-> (Znth 2 ord 0))
  **  (IntArray.missing_i order 2 0 3 ord )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_6 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (row_ptr: Z) (who: Z) (pos: Z) (i: Z) (acc: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH15 : (0 <= who)) (PreH16 : (who < 3)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= acc)) (PreH21 : (acc <= 200000000000)) (PreH22 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH23 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc )),
  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (Int64Array.full row_ptr n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (i < n) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos i acc ) ”
  &&  (((row_ptr + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) 0))
  **  (Int64Array.missing_i row_ptr i 0 n ((@Znth (@list Z)) (who) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z))) )
  **  (Int64PtrArray2.missing_i v 3 who row_ptr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (who * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_7 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (acc >= need) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc ) ”
  &&  (((( &( "left" ) ) + (who * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "left" ) ) who 0 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_8 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (pos: Z) (who: Z) (acc: Z)  (PreH1 : (acc >= need)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (CakeOrder ord )) (PreH13 : (((@Zlength Z) (ord)) = 3)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= n)) (PreH16 : (who = ((@Znth Z) (2) (ord) (0)))) (PreH17 : (0 <= who)) (PreH18 : (who < 3)) (PreH19 : (0 <= acc)) (PreH20 : (acc <= 200000000000)) (PreH21 : (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights )) (PreH22 : (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc )),
  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((pos + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.undef_full out 6 )
|--
  “ (acc >= need) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (who = ((@Znth Z) (2) (ord) (0))) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (0 <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (GreedyRawState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) ord need 2 pos lefts rights ) ”
  &&  “ (SuffixSumState ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) who pos n acc ) ”
  &&  (((( &( "right" ) ) + (who * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "right" ) ) who 0 3 rights )
  **  (IntArray.full ( &( "left" ) ) 3 ((@replace_Znth Z) (who) ((pos + 1 )) (lefts)) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )
.

Definition try_order_partial_solve_wit_9 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  “ (i < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * i )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (((( &( "left" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i lefts 0))
  **  (IntArray.missing_i ( &( "left" ) ) i 0 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
.

Definition try_order_partial_solve_wit_10 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
  **  (IntArray.undef_seg out (2 * i ) 6 )
|--
  “ (i < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * i )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (((out + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 (2 * i ) raw_prefix )
.

Definition try_order_partial_solve_wit_11 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
|--
  “ (i < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * i )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (((( &( "right" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i rights 0))
  **  (IntArray.missing_i ( &( "right" ) ) i 0 3 rights )
  **  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
.

Definition try_order_partial_solve_wit_12 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (ord: (@list Z)) (v: Z) (n: Z) (need: Z) (order: Z) (out: Z) (lefts: (@list Z)) (rights: (@list Z)) (raw_prefix: (@list Z)) (pos: Z) (who: Z) (acc: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= pos)) (PreH3 : (pos <= n)) (PreH4 : (0 <= who)) (PreH5 : (who < 3)) (PreH6 : (need <= acc)) (PreH7 : (acc <= 200000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 3)) (PreH10 : (((@Zlength Z) (raw_prefix)) = (2 * i ))) (PreH11 : (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 )))),
  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((2 * i ) + 1 ) 6 )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
|--
  “ (i < 3) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= who) ”
  &&  “ (who < 3) ”
  &&  “ (need <= acc) ”
  &&  “ (acc <= 200000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength Z) (raw_prefix)) = (2 * i )) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) ((OutputBounds (lefts) (rights)))) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (2 * i ))) -> ((Znth j raw_prefix 0) = ((Znth j (OutputBounds (lefts) (rights)) 0) + 1 ))) ”
  &&  (((out + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (((2 * i ) + 1 ) + 1 ) 6 )
  **  (IntArray.full ( &( "right" ) ) 3 rights )
  **  (IntArray.seg out 0 ((2 * i ) + 1 ) ((@app Z) (raw_prefix) (((@cons Z) ((Znth i lefts 0)) ((@nil Z))))) )
  **  (IntArray.full ( &( "left" ) ) 3 lefts )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_4 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_7 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_11 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_15 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  ((( &( "total" ) )) # Int64  |->_)
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@repeat_Z Z) (0) (1)))))))))))))))))))))))))))))))))))) )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = 0)),
  ((( &( "row0" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "row0" ) )) # Ptr  |-> row0)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> (total + (Znth i a 0) ))
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> (total + (Znth i a 0) ))
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((total + (Znth i a 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (Znth i a 0) )) ”
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((total + (Znth i a 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (Znth i a 0) )) ”
).

Definition solver_safety_wit_24_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((total + (Znth i a 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_24_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((INT64_MIN) <= (total + (Znth i a 0) )) ”
.

Definition solver_safety_wit_25 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (((total + 2 ) <> (INT64_MIN)) \/ (3 <> (-1))) ”
  &&  “ (3 <> 0) ”
.

Definition solver_safety_wit_26 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ ((total + 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + 2 )) ”
.

Definition solver_safety_wit_27 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_28 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_29 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int64  |-> ((total + 2 ) ÷ 3 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (0 <= z)) (PreH13 : (z <= 6)) (PreH14 : (OrderTable table )) (PreH15 : (FailedOrders a b c z )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition solver_safety_wit_31 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z)  (PreH1 : (z < 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  ((( &( "ordp" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ ((3 * z ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * z )) ”
.

Definition solver_safety_wit_32 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z)  (PreH1 : (z < 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  ((( &( "ordp" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z)  (PreH1 : (z < 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  ((( &( "ordp" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_34 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z) (result: (@list Z)) (raw_result: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 )))) (PreH4 : (3 <= ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (a)) <= 200000)) (PreH6 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH8 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH9 : (Pre a b c )) (PreH10 : (n = ((@Zlength Z) (a)))) (PreH11 : (total = (sum (a)))) (PreH12 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH13 : (1 <= need)) (PreH14 : (need <= 200000000000)) (PreH15 : (0 <= z)) (PreH16 : (z < 6)) (PreH17 : (FailedOrders a b c z )) (PreH18 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH19 : (OrderTable table )) (PreH20 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH21 : (((@Zlength Z) (before)) = (3 * z ))) (PreH22 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH23 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH24 : (OrderAt z (OrderFor (z)) )) (PreH25 : (CakeOrder (OrderFor (z)) )) (PreH26 : (retval = 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ordp" ) )) # Ptr  |-> ordp)
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ False ”
.

Definition solver_safety_wit_35 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) )) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (total = (sum (a)))) (PreH11 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH12 : (1 <= need)) (PreH13 : (need <= 200000000000)) (PreH14 : (0 <= z)) (PreH15 : (z < 6)) (PreH16 : (FailedOrders a b c z )) (PreH17 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH18 : (OrderTable table )) (PreH19 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH20 : (((@Zlength Z) (before)) = (3 * z ))) (PreH21 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH22 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH23 : (OrderAt z (OrderFor (z)) )) (PreH24 : (CakeOrder (OrderFor (z)) )) (PreH25 : (retval <> 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ordp" ) )) # Ptr  |-> ordp)
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ False ”
.

Definition solver_safety_wit_36 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (result: (@list Z)) (raw_result: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (total = (sum (a)))) (PreH2 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH3 : (0 <= z)) (PreH4 : (z < 6)) (PreH5 : (ok = 1)) (PreH6 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH7 : (Spec a b c ((@Some (@list Z)) (result)) )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j result 0) + 1 )))) (PreH9 : (OrderTable table )) (PreH10 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH11 : (((@Zlength Z) (before)) = (3 * z ))) (PreH12 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH13 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ordp" ) )) # Ptr  |-> ordp)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : (Pre a b c )) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (total = (sum (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (0 <= z)) (PreH12 : (z < 6)) (PreH13 : (ok = 0)) (PreH14 : (OrderTable table )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (FailedOrders a b c (z + 1 ) )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : (Pre a b c )) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (total = (sum (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (0 <= z)) (PreH12 : (z < 6)) (PreH13 : (ok = 0)) (PreH14 : (OrderTable table )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (FailedOrders a b c (z + 1 ) )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (row0_addr: Z) (total: Z) (need: Z)  (PreH1 : (total = (sum (a)))) (PreH2 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH3 : (FailedOrders a b c 6 )) (PreH4 : (Spec a b c (@None (@list Z)) )) (PreH5 : (OrderTable table )),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "row0" ) )) # Ptr  |-> row0_addr)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@repeat_Z Z) (0) (1)))))))))))))))))))))))))))))))))))) )
  **  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  EX (row0: Z) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (0 = 0) ”
  &&  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
|--
  EX (row0: Z) ,
  “ (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@repeat_Z Z) (0) (1)))))))))))))))))))))))))))))))))))) = ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z)))))))))))))))))))))))))))))))))))))) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
).

Definition solver_entail_wit_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = 0)),
  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (total = (sum (((@sublist Z) (0) (0) (a))))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200000000000) ”
  &&  (Int64PtrArray2.missing_i v 3 0 row0 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0)
  **  (Int64Array.full row0 n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = 0)),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (a))))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = 0)),
  (0 = (sum (((@sublist Z) (0) (0) (a)))))
.

Definition solver_entail_wit_3 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64Array.full row0_addr n a )
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((total + (Znth i a 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (a))))) ”
  &&  “ (0 <= (total + (Znth i a 0) )) ”
  &&  “ ((total + (Znth i a 0) ) <= 200000000000) ”
  &&  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  TT && emp 
|--
  “ ((total + (Znth i a 0) ) <= 200000000000) ”
  &&  “ (0 <= (total + (Znth i a 0) )) ”
  &&  “ ((total + (Znth i a 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (a))))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  ((total + (Znth i a 0) ) <= 200000000000)
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (0 <= (total + (Znth i a 0) ))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  ((total + (Znth i a 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (a)))))
.

Definition solver_entail_wit_4 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200000000000) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
|--
  “ (total = (sum (a))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
|--
  “ (total = (sum (a))) ”
.

Definition solver_entail_wit_4_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
|--
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
.

Definition solver_entail_wit_5 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  EX (table: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (((total + 2 ) ÷ 3 ) = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= ((total + 2 ) ÷ 3 )) ”
  &&  “ (((total + 2 ) ÷ 3 ) <= 200000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 6) ”
  &&  “ (OrderTable table ) ”
  &&  “ (FailedOrders a b c 0 ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  TT && emp 
|--
  “ (FailedOrders a b c 0 ) ”
  &&  “ (OrderTable ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) ) ”
  &&  “ (((total + 2 ) ÷ 3 ) <= 200000000000) ”
  &&  “ (1 <= ((total + 2 ) ÷ 3 )) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  (FailedOrders a b c 0 )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  (OrderTable ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  (((total + 2 ) ÷ 3 ) <= 200000000000)
.

Definition solver_entail_wit_5_split_goal_4 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (total: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 200000000000)),
  (1 <= ((total + 2 ) ÷ 3 ))
.

Definition solver_entail_wit_6 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z < 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  EX (table_2: (@list Z))  (before: (@list Z))  (after: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ ((( &( "orders" ) ) + ((3 * z ) * sizeof(INT))) = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table_2 ) ”
  &&  “ (table_2 = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.full (( &( "orders" ) ) + ((3 * z ) * sizeof(INT))) 3 (OrderFor (z)) )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z < 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  EX (before: (@list Z))  (after: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ ((( &( "orders" ) ) + ((3 * z ) * sizeof(INT))) = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))) ) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.full (( &( "orders" ) ) + ((3 * z ) * sizeof(INT))) 3 (OrderFor (z)) )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
).

Definition solver_entail_wit_7_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) )) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (total = (sum (a)))) (PreH11 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH12 : (1 <= need)) (PreH13 : (need <= 200000000000)) (PreH14 : (0 <= z)) (PreH15 : (z < 6)) (PreH16 : (FailedOrders a b c z )) (PreH17 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH18 : (OrderTable table )) (PreH19 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH20 : (((@Zlength Z) (before)) = (3 * z ))) (PreH21 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH22 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH23 : (OrderAt z (OrderFor (z)) )) (PreH24 : (CakeOrder (OrderFor (z)) )) (PreH25 : (retval = 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ (retval = 0) ”
  &&  “ (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) ) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table ) ”
  &&  “ (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  “ (retval = 0) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
.

Definition solver_entail_wit_7_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z) (result: (@list Z)) (raw_result: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 )))) (PreH4 : (3 <= ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (a)) <= 200000)) (PreH6 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH8 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH9 : (Pre a b c )) (PreH10 : (n = ((@Zlength Z) (a)))) (PreH11 : (total = (sum (a)))) (PreH12 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH13 : (1 <= need)) (PreH14 : (need <= 200000000000)) (PreH15 : (0 <= z)) (PreH16 : (z < 6)) (PreH17 : (FailedOrders a b c z )) (PreH18 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH19 : (OrderTable table )) (PreH20 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH21 : (((@Zlength Z) (before)) = (3 * z ))) (PreH22 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH23 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH24 : (OrderAt z (OrderFor (z)) )) (PreH25 : (CakeOrder (OrderFor (z)) )) (PreH26 : (retval = 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ (retval = 0) ”
  &&  “ (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) ) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table ) ”
  &&  “ (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  “ (retval = 0) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
.

Definition solver_entail_wit_8_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) )) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (total = (sum (a)))) (PreH11 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH12 : (1 <= need)) (PreH13 : (need <= 200000000000)) (PreH14 : (0 <= z)) (PreH15 : (z < 6)) (PreH16 : (FailedOrders a b c z )) (PreH17 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH18 : (OrderTable table )) (PreH19 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH20 : (((@Zlength Z) (before)) = (3 * z ))) (PreH21 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH22 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH23 : (OrderAt z (OrderFor (z)) )) (PreH24 : (CakeOrder (OrderFor (z)) )) (PreH25 : (retval <> 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  EX (result: (@list Z))  (raw_result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table ) ”
  &&  “ (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  “ (retval <> 0) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
.

Definition solver_entail_wit_8_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z) (result: (@list Z)) (raw_result: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 )))) (PreH4 : (3 <= ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (a)) <= 200000)) (PreH6 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH8 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH9 : (Pre a b c )) (PreH10 : (n = ((@Zlength Z) (a)))) (PreH11 : (total = (sum (a)))) (PreH12 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH13 : (1 <= need)) (PreH14 : (need <= 200000000000)) (PreH15 : (0 <= z)) (PreH16 : (z < 6)) (PreH17 : (FailedOrders a b c z )) (PreH18 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH19 : (OrderTable table )) (PreH20 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH21 : (((@Zlength Z) (before)) = (3 * z ))) (PreH22 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH23 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH24 : (OrderAt z (OrderFor (z)) )) (PreH25 : (CakeOrder (OrderFor (z)) )) (PreH26 : (retval <> 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ (retval = 1) ”
  &&  “ (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table ) ”
  &&  “ (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  “ (retval <> 0) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
.

Definition solver_entail_wit_9 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z) (result: (@list Z)) (raw_result: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 )))) (PreH4 : (3 <= ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (a)) <= 200000)) (PreH6 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH8 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH9 : (Pre a b c )) (PreH10 : (n = ((@Zlength Z) (a)))) (PreH11 : (total = (sum (a)))) (PreH12 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH13 : (1 <= need)) (PreH14 : (need <= 200000000000)) (PreH15 : (0 <= z)) (PreH16 : (z < 6)) (PreH17 : (FailedOrders a b c z )) (PreH18 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH19 : (OrderTable table )) (PreH20 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH21 : (((@Zlength Z) (before)) = (3 * z ))) (PreH22 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH23 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH24 : (OrderAt z (OrderFor (z)) )) (PreH25 : (CakeOrder (OrderFor (z)) )) (PreH26 : (retval <> 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.full out 6 raw_result )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  EX (table_2: (@list Z))  (before_2: (@list Z))  (after_2: (@list Z))  (result_2: (@list Z))  (raw_result_2: (@list Z)) ,
  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (retval = 1) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (Spec a b c ((@Some (@list Z)) (result_2)) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result_2 0) = ((Znth j result_2 0) + 1 ))) ”
  &&  “ (OrderTable table_2 ) ”
  &&  “ (table_2 = ((@app Z) (before_2) (((@app Z) ((OrderFor (z))) (after_2))))) ”
  &&  “ (((@Zlength Z) (before_2)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after_2)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result_2 )
  **  (IntArray.full ( &( "orders" ) ) 18 table_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z) (result: (@list Z)) (raw_result: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) ((@Some (@list Z)) (result)) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 )))) (PreH4 : (3 <= ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (a)) <= 200000)) (PreH6 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH8 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH9 : (Pre a b c )) (PreH10 : (n = ((@Zlength Z) (a)))) (PreH11 : (total = (sum (a)))) (PreH12 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH13 : (1 <= need)) (PreH14 : (need <= 200000000000)) (PreH15 : (0 <= z)) (PreH16 : (z < 6)) (PreH17 : (FailedOrders a b c z )) (PreH18 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH19 : (OrderTable table )) (PreH20 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH21 : (((@Zlength Z) (before)) = (3 * z ))) (PreH22 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH23 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH24 : (OrderAt z (OrderFor (z)) )) (PreH25 : (CakeOrder (OrderFor (z)) )) (PreH26 : (retval <> 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  EX (before_2: (@list Z))  (after_2: (@list Z))  (result_2: (@list Z)) ,
  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (retval = 1) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (Spec a b c ((@Some (@list Z)) (result_2)) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j result_2 0) + 1 ))) ”
  &&  “ (OrderTable ((@app Z) (before_2) (((@app Z) ((OrderFor (z))) (after_2)))) ) ”
  &&  “ (((@Zlength Z) (before_2)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after_2)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@app Z) (before_2) (((@app Z) ((OrderFor (z))) (after_2)))) )
).

Definition solver_entail_wit_10 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) )) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (total = (sum (a)))) (PreH11 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH12 : (1 <= need)) (PreH13 : (need <= 200000000000)) (PreH14 : (0 <= z)) (PreH15 : (z < 6)) (PreH16 : (FailedOrders a b c z )) (PreH17 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH18 : (OrderTable table )) (PreH19 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH20 : (((@Zlength Z) (before)) = (3 * z ))) (PreH21 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH22 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH23 : (OrderAt z (OrderFor (z)) )) (PreH24 : (CakeOrder (OrderFor (z)) )) (PreH25 : (retval = 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  EX (table_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (retval = 0) ”
  &&  “ (OrderTable table_2 ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (FailedOrders a b c (z + 1 ) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (TryOrderSpec a b c (OrderFor (z)) (@None (@list Z)) )) (PreH3 : (3 <= ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (a)) <= 200000)) (PreH5 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH7 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH8 : (Pre a b c )) (PreH9 : (n = ((@Zlength Z) (a)))) (PreH10 : (total = (sum (a)))) (PreH11 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH12 : (1 <= need)) (PreH13 : (need <= 200000000000)) (PreH14 : (0 <= z)) (PreH15 : (z < 6)) (PreH16 : (FailedOrders a b c z )) (PreH17 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH18 : (OrderTable table )) (PreH19 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH20 : (((@Zlength Z) (before)) = (3 * z ))) (PreH21 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH22 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH23 : (OrderAt z (OrderFor (z)) )) (PreH24 : (CakeOrder (OrderFor (z)) )) (PreH25 : (retval = 0)),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  EX (table_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (retval = 0) ”
  &&  “ (OrderTable table_2 ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (FailedOrders a b c (z + 1 ) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ( &( "orders" ) ) 18 table_2 )
).

Definition solver_entail_wit_11 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : (Pre a b c )) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (total = (sum (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (0 <= z)) (PreH12 : (z < 6)) (PreH13 : (ok = 0)) (PreH14 : (OrderTable table )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (FailedOrders a b c (z + 1 ) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  EX (table_2: (@list Z)) ,
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= 6) ”
  &&  “ (OrderTable table_2 ) ”
  &&  “ (FailedOrders a b c (z + 1 ) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : (Pre a b c )) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (total = (sum (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (0 <= z)) (PreH12 : (z < 6)) (PreH13 : (ok = 0)) (PreH14 : (OrderTable table )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (FailedOrders a b c (z + 1 ) )),
  TT && emp 
|--
  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : (Pre a b c )) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (total = (sum (a)))) (PreH8 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH9 : (1 <= need)) (PreH10 : (need <= 200000000000)) (PreH11 : (0 <= z)) (PreH12 : (z < 6)) (PreH13 : (ok = 0)) (PreH14 : (OrderTable table )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (FailedOrders a b c (z + 1 ) )),
  forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))
.

Definition solver_entail_wit_12 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z >= 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table )
|--
  EX (table_2: (@list Z)) ,
  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (FailedOrders a b c 6 ) ”
  &&  “ (Spec a b c (@None (@list Z)) ) ”
  &&  “ (OrderTable table_2 ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 table_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z >= 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  TT && emp 
|--
  “ (Spec a b c (@None (@list Z)) ) ”
  &&  “ (FailedOrders a b c 6 ) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z >= 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  (Spec a b c (@None (@list Z)) )
.

Definition solver_entail_wit_12_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (n: Z) (table: (@list Z)) (total: Z) (need: Z) (z: Z)  (PreH1 : (z >= 6)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (total = (sum (a)))) (PreH10 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH11 : (1 <= need)) (PreH12 : (need <= 200000000000)) (PreH13 : (0 <= z)) (PreH14 : (z <= 6)) (PreH15 : (OrderTable table )) (PreH16 : (FailedOrders a b c z )),
  (FailedOrders a b c 6 )
.

Definition solver_return_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (out: Z) (table: (@list Z)) (total: Z) (need: Z)  (PreH1 : (total = (sum (a)))) (PreH2 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH3 : (FailedOrders a b c 6 )) (PreH4 : (Spec a b c (@None (@list Z)) )) (PreH5 : (OrderTable table )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
|--
  “ (0 = 0) ”
  &&  “ (Spec a b c (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
.

Definition solver_return_wit_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (result: (@list Z)) (raw_result: (@list Z)) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (total = (sum (a)))) (PreH2 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH3 : (0 <= z)) (PreH4 : (z < 6)) (PreH5 : (ok = 1)) (PreH6 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH7 : (Spec a b c ((@Some (@list Z)) (result)) )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j result 0) + 1 )))) (PreH9 : (OrderTable table )) (PreH10 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH11 : (((@Zlength Z) (before)) = (3 * z ))) (PreH12 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH13 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result )
|--
  EX (result_2: (@list Z))  (raw_result_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (Spec a b c ((@Some (@list Z)) (result_2)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result_2 0) = ((Znth i result_2 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (result: (@list Z)) (raw_result: (@list Z)) (total: Z) (need: Z) (z: Z) (ok: Z) (ordp: Z)  (PreH1 : (total = (sum (a)))) (PreH2 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH3 : (0 <= z)) (PreH4 : (z < 6)) (PreH5 : (ok = 1)) (PreH6 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH7 : (Spec a b c ((@Some (@list Z)) (result)) )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 6)) -> ((Znth j raw_result 0) = ((Znth j result 0) + 1 )))) (PreH9 : (OrderTable table )) (PreH10 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH11 : (((@Zlength Z) (before)) = (3 * z ))) (PreH12 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH13 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))),
  TT && emp 
|--
  EX (result_2: (@list Z)) ,
  “ (Spec a b c ((@Some (@list Z)) (result_2)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result_2 0) + 1 ))) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (row0_addr: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= ((@Zlength Z) (a)))) (PreH3 : (((@Zlength Z) (a)) <= 200000)) (PreH4 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH6 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH7 : (Pre a b c )) (PreH8 : (n = ((@Zlength Z) (a)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (total = (sum (((@sublist Z) (0) (i) (a)))))) (PreH12 : (0 <= total)) (PreH13 : (total <= 200000000000)),
  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (Int64Array.full row0_addr n a )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
|--
  “ (i < n) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (total = (sum (((@sublist Z) (0) (i) (a))))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200000000000) ”
  &&  (((row0_addr + (i * sizeof(INT64)))) # Int64  |-> (Znth i a 0))
  **  (Int64Array.missing_i row0_addr i 0 n a )
  **  (Int64PtrArray2.missing_i v 3 0 row0_addr ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (((v + (0 * sizeof(PTR)))) # Ptr  |-> row0_addr)
  **  (IntArray.undef_full out 6 )
  **  (IntArray.full ( &( "orders" ) ) 18 ((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (1) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (2) (((@cons Z) (0) (((@cons Z) (1) (((@cons Z) (2) (((@cons Z) (1) (((@cons Z) (0) ((@nil Z))))))))))))))))))))))))))))))))))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (v: Z) (n: Z) (out: Z) (table: (@list Z)) (before: (@list Z)) (after: (@list Z)) (total: Z) (need: Z) (z: Z) (ordp: Z)  (PreH1 : (3 <= ((@Zlength Z) (a)))) (PreH2 : (((@Zlength Z) (a)) <= 200000)) (PreH3 : (((@Zlength Z) (b)) = ((@Zlength Z) (a)))) (PreH4 : (((@Zlength Z) (c)) = ((@Zlength Z) (a)))) (PreH5 : forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000)))) (PreH6 : (Pre a b c )) (PreH7 : (n = ((@Zlength Z) (a)))) (PreH8 : (total = (sum (a)))) (PreH9 : (need = (((sum (a)) + 2 ) ÷ 3 ))) (PreH10 : (1 <= need)) (PreH11 : (need <= 200000000000)) (PreH12 : (0 <= z)) (PreH13 : (z < 6)) (PreH14 : (FailedOrders a b c z )) (PreH15 : (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) ))) (PreH16 : (OrderTable table )) (PreH17 : (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after)))))) (PreH18 : (((@Zlength Z) (before)) = (3 * z ))) (PreH19 : (((@Zlength Z) ((OrderFor (z)))) = 3)) (PreH20 : (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) ))) (PreH21 : (OrderAt z (OrderFor (z)) )) (PreH22 : (CakeOrder (OrderFor (z)) )),
  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
|--
  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (total = (sum (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (1 <= need) ”
  &&  “ (need <= 200000000000) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 6) ”
  &&  “ (FailedOrders a b c z ) ”
  &&  “ (ordp = (( &( "orders" ) ) + ((3 * z ) * sizeof(INT) ) )) ”
  &&  “ (OrderTable table ) ”
  &&  “ (table = ((@app Z) (before) (((@app Z) ((OrderFor (z))) (after))))) ”
  &&  “ (((@Zlength Z) (before)) = (3 * z )) ”
  &&  “ (((@Zlength Z) ((OrderFor (z)))) = 3) ”
  &&  “ (((@Zlength Z) (after)) = (18 - (3 * (z + 1 ) ) )) ”
  &&  “ (OrderAt z (OrderFor (z)) ) ”
  &&  “ (CakeOrder (OrderFor (z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full ordp 3 (OrderFor (z)) )
  **  (IntArray.undef_full out 6 )
  **  (IntArray.seg ( &( "orders" ) ) 0 (3 * z ) before )
  **  (IntArray.seg ( &( "orders" ) ) (3 * (z + 1 ) ) 18 after )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_try_order_safety_wit_1 : try_order_safety_wit_1.
Axiom proof_of_try_order_safety_wit_2 : try_order_safety_wit_2.
Axiom proof_of_try_order_safety_wit_3 : try_order_safety_wit_3.
Axiom proof_of_try_order_safety_wit_4 : try_order_safety_wit_4.
Axiom proof_of_try_order_safety_wit_5 : try_order_safety_wit_5.
Axiom proof_of_try_order_safety_wit_6 : try_order_safety_wit_6.
Axiom proof_of_try_order_safety_wit_7 : try_order_safety_wit_7.
Axiom proof_of_try_order_safety_wit_8 : try_order_safety_wit_8.
Axiom proof_of_try_order_safety_wit_9 : try_order_safety_wit_9.
Axiom proof_of_try_order_safety_wit_10 : try_order_safety_wit_10.
Axiom proof_of_try_order_safety_wit_11 : try_order_safety_wit_11.
Axiom proof_of_try_order_safety_wit_12 : try_order_safety_wit_12.
Axiom proof_of_try_order_safety_wit_13 : try_order_safety_wit_13.
Axiom proof_of_try_order_safety_wit_14 : try_order_safety_wit_14.
Axiom proof_of_try_order_safety_wit_15 : try_order_safety_wit_15.
Axiom proof_of_try_order_safety_wit_16 : try_order_safety_wit_16.
Axiom proof_of_try_order_safety_wit_17 : try_order_safety_wit_17.
Axiom proof_of_try_order_safety_wit_18 : try_order_safety_wit_18.
Axiom proof_of_try_order_safety_wit_19 : try_order_safety_wit_19.
Axiom proof_of_try_order_safety_wit_20 : try_order_safety_wit_20.
Axiom proof_of_try_order_safety_wit_21 : try_order_safety_wit_21.
Axiom proof_of_try_order_safety_wit_22 : try_order_safety_wit_22.
Axiom proof_of_try_order_safety_wit_23 : try_order_safety_wit_23.
Axiom proof_of_try_order_safety_wit_24 : try_order_safety_wit_24.
Axiom proof_of_try_order_safety_wit_25 : try_order_safety_wit_25.
Axiom proof_of_try_order_safety_wit_26 : try_order_safety_wit_26.
Axiom proof_of_try_order_safety_wit_27 : try_order_safety_wit_27.
Axiom proof_of_try_order_safety_wit_28 : try_order_safety_wit_28.
Axiom proof_of_try_order_safety_wit_29 : try_order_safety_wit_29.
Axiom proof_of_try_order_safety_wit_30 : try_order_safety_wit_30.
Axiom proof_of_try_order_safety_wit_31 : try_order_safety_wit_31.
Axiom proof_of_try_order_safety_wit_32 : try_order_safety_wit_32.
Axiom proof_of_try_order_safety_wit_33 : try_order_safety_wit_33.
Axiom proof_of_try_order_safety_wit_34 : try_order_safety_wit_34.
Axiom proof_of_try_order_safety_wit_35 : try_order_safety_wit_35.
Axiom proof_of_try_order_safety_wit_36 : try_order_safety_wit_36.
Axiom proof_of_try_order_safety_wit_37 : try_order_safety_wit_37.
Axiom proof_of_try_order_entail_wit_1 : try_order_entail_wit_1.
Axiom proof_of_try_order_entail_wit_2 : try_order_entail_wit_2.
Axiom proof_of_try_order_entail_wit_3 : try_order_entail_wit_3.
Axiom proof_of_try_order_entail_wit_4 : try_order_entail_wit_4.
Axiom proof_of_try_order_entail_wit_5_1 : try_order_entail_wit_5_1.
Axiom proof_of_try_order_entail_wit_5_2 : try_order_entail_wit_5_2.
Axiom proof_of_try_order_entail_wit_6 : try_order_entail_wit_6.
Axiom proof_of_try_order_entail_wit_7 : try_order_entail_wit_7.
Axiom proof_of_try_order_entail_wit_8 : try_order_entail_wit_8.
Axiom proof_of_try_order_entail_wit_9 : try_order_entail_wit_9.
Axiom proof_of_try_order_entail_wit_10 : try_order_entail_wit_10.
Axiom proof_of_try_order_entail_wit_11 : try_order_entail_wit_11.
Axiom proof_of_try_order_entail_wit_12 : try_order_entail_wit_12.
Axiom proof_of_try_order_entail_wit_13 : try_order_entail_wit_13.
Axiom proof_of_try_order_entail_wit_14 : try_order_entail_wit_14.
Axiom proof_of_try_order_entail_wit_15 : try_order_entail_wit_15.
Axiom proof_of_try_order_entail_wit_16 : try_order_entail_wit_16.
Axiom proof_of_try_order_return_wit_1 : try_order_return_wit_1.
Axiom proof_of_try_order_return_wit_2 : try_order_return_wit_2.
Axiom proof_of_try_order_return_wit_3 : try_order_return_wit_3.
Axiom proof_of_try_order_partial_solve_wit_1 : try_order_partial_solve_wit_1.
Axiom proof_of_try_order_partial_solve_wit_2 : try_order_partial_solve_wit_2.
Axiom proof_of_try_order_partial_solve_wit_3 : try_order_partial_solve_wit_3.
Axiom proof_of_try_order_partial_solve_wit_4 : try_order_partial_solve_wit_4.
Axiom proof_of_try_order_partial_solve_wit_5 : try_order_partial_solve_wit_5.
Axiom proof_of_try_order_partial_solve_wit_6 : try_order_partial_solve_wit_6.
Axiom proof_of_try_order_partial_solve_wit_7 : try_order_partial_solve_wit_7.
Axiom proof_of_try_order_partial_solve_wit_8 : try_order_partial_solve_wit_8.
Axiom proof_of_try_order_partial_solve_wit_9 : try_order_partial_solve_wit_9.
Axiom proof_of_try_order_partial_solve_wit_10 : try_order_partial_solve_wit_10.
Axiom proof_of_try_order_partial_solve_wit_11 : try_order_partial_solve_wit_11.
Axiom proof_of_try_order_partial_solve_wit_12 : try_order_partial_solve_wit_12.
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
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
