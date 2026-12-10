From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module array_to_list.
Definition default : naive_C_Rules.Spec ([ * i32; i32],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32],  * struct "list")%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as a), (_ as n)) retval =>
  ((sll retval l )
  **  (IntArray.full a n l )))
  F.
End array_to_list.
Module malloc_list.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> data0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)))
  F.
End malloc_list.
Module memset.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as value))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as value))) (_ : unit) =>
  (EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l 0) = value)) ”
  &&  (IntArray.full a n l )))
  F.
End memset.
Module array_max.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (0 <= (Znth i l 0))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ ((n = 0) -> (retval = (-1))) ”
  &&  “ ((0 < n) -> (exists (i : Z), (((0 <= i) /\ (i < n)) /\ (retval = (Znth i l 0))) /\ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l 0) <= retval)))) ”
  &&  (IntArray.full a n l )))
  F.
End array_max.
Module pointwise_mul.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full c n )))
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) (_ : unit) =>
  (EX (l3: (@list Z)) ,
  “ (((@Zlength Z) (l3)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l3 0) = ((Znth i l1 0) * (Znth i l2 0) ))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full c n l3 )))
  F.
End pointwise_mul.
Module array_vector_sum.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full ret n )))
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) (_ : unit) =>
  (EX (l3: (@list Z)) ,
  “ (((@Zlength Z) (l3)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l3 0) = ((Znth i l1 0) + (Znth i l2 0) ))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full ret n l3 )))
  F.
End array_vector_sum.
Module array_swap.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (IntArray.full a n l1 )
  **  (IntArray.full b n l2 )))
  (fun '((_ as a), ((_ as b), (_ as n))) (_ : unit) =>
  ((IntArray.full a n l2 )
  **  (IntArray.full b n l1 )))
  F.
End array_swap.
Module array_concat.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * i32;  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
  **  (IntArray.undef_full ret (n + m ) )))
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) (_ : unit) =>
  ((IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
  **  (IntArray.full ret (n + m ) ((@app Z) (l1) (l2)) )))
  F.
End array_concat.
Module array_copy1.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full dest n )
  **  (IntArray.full src n l )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((IntArray.full dest n l )
  **  (IntArray.full src n l )))
  F.
End array_copy1.
Module arr_sum.
Definition default : naive_C_Rules.Spec ([i32;  * u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * u32], u32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (UIntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (UIntArray.full a n l )))
  F.
End arr_sum.
End Specs.

Module FnPtrSpec.
Module array_to_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_to_list" ) ) Specs.array_to_list.default.
End array_to_list.
Module malloc_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list" ) ) Specs.malloc_list.default.
End malloc_list.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
Module array_max.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_max" ) ) Specs.array_max.default.
End array_max.
Module pointwise_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "pointwise_mul" ) ) Specs.pointwise_mul.default.
End pointwise_mul.
Module array_vector_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_vector_sum" ) ) Specs.array_vector_sum.default.
End array_vector_sum.
Module array_swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_swap" ) ) Specs.array_swap.default.
End array_swap.
Module array_concat.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_concat" ) ) Specs.array_concat.default.
End array_concat.
Module array_copy1.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_copy1" ) ) Specs.array_copy1.default.
End array_copy1.
Module arr_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum" ) ) Specs.arr_sum.default.
End arr_sum.
End FnPtrSpec.

(*----- Function arr_sum -----*)

Definition arr_sum_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # UInt  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (UIntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # UInt  |-> (unsigned_last_nbits ((ret + (Znth i l 0) )) (32)))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (UIntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # UInt  |-> (unsigned_last_nbits ((ret + (Znth i l 0) )) (32)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (UIntArray.full a n l )
|--
  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  (UIntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  emp
).

Definition arr_sum_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (UIntArray.full a n l )
|--
  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ ((unsigned_last_nbits ((ret + (Znth i l 0) )) (32)) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (UIntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((ret + (Znth i l 0) )) (32)) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((unsigned_last_nbits ((ret + (Znth i l 0) )) (32)) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (UIntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (UIntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (UIntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i a i 0 n l )
.

(*----- Function array_copy1 -----*)

Definition array_copy1_safety_wit_1 :=
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_full dest n )
  **  (IntArray.full src n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_copy1_safety_wit_2 :=
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg dest 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full src n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_copy1_safety_wit_3 :=
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg dest 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full src n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_copy1_entail_wit_1 :=
(
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.undef_full dest n )
  **  (IntArray.full src n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg dest 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (IntArray.undef_seg dest 0 n )
  **  (IntArray.full src n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (l)) = (@nil Z)) ”
  &&  emp
).

Definition array_copy1_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (((@sublist Z) (0) (0) (l)) = (@nil Z))
.

Definition array_copy1_entail_wit_2 :=
(
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg dest 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full src n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg dest 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full src n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l))) ”
  &&  emp
).

Definition array_copy1_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l)))
.

Definition array_copy1_return_wit_1 :=
(
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg dest 0 i ((@sublist Z) (0) (i) (l)) )
  **  (IntArray.undef_seg dest i n )
  **  (IntArray.full src n l )
|--
  (IntArray.full dest n l )
  **  (IntArray.full src n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (i) (l)) = l) ”
  &&  emp
).

Definition array_copy1_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (((@sublist Z) (0) (i) (l)) = l)
.

Definition array_copy1_partial_solve_wit_1 :=
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg dest 0 i ((@sublist Z) (0) (i) (l)) )
  **  (IntArray.undef_seg dest i n )
  **  (IntArray.full src n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((src + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i src i 0 n l )
  **  (IntArray.seg dest 0 i ((@sublist Z) (0) (i) (l)) )
  **  (IntArray.undef_seg dest i n )
.

Definition array_copy1_partial_solve_wit_2 :=
forall (l: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full src n l )
  **  (IntArray.seg dest 0 i ((@sublist Z) (0) (i) (l)) )
  **  (IntArray.undef_seg dest i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((dest + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full src n l )
  **  (IntArray.seg dest 0 i ((@sublist Z) (0) (i) (l)) )
.

(*----- Function array_concat -----*)

Definition array_concat_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
  **  (IntArray.undef_full ret (n + m ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_concat_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@cons Z) ((Znth i l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full b m l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_concat_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@cons Z) ((Znth i l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full b m l2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_concat_safety_wit_4 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_concat_safety_wit_5 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.undef_seg ret (n + i ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ ((n + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + i )) ”
.

Definition array_concat_safety_wit_6 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 ((n + i ) + 1 ) ((@app Z) (((@app Z) (l1) (((@sublist Z) (0) (i) (l2))))) (((@cons Z) ((Znth i l2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret ((n + i ) + 1 ) (n + m ) )
  **  (IntArray.full b m l2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n l1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_concat_safety_wit_7 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 ((n + i ) + 1 ) ((@app Z) (((@app Z) (l1) (((@sublist Z) (0) (i) (l2))))) (((@cons Z) ((Znth i l2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret ((n + i ) + 1 ) (n + m ) )
  **  (IntArray.full b m l2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n l1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_concat_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
  **  (IntArray.undef_full ret (n + m ) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg ret 0 0 ((@sublist Z) (0) (0) (l1)) )
  **  (IntArray.undef_seg ret 0 (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
) \/
(
forall (l1: (@list Z)) (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (l1)) = (@nil Z)) ”
  &&  emp
).

Definition array_concat_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  (((@sublist Z) (0) (0) (l1)) = (@nil Z))
.

Definition array_concat_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@cons Z) ((Znth i l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg ret 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l1)) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
) \/
(
forall (l1: (@list Z)) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@cons Z) ((Znth i l1 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l1))) ”
  &&  emp
).

Definition array_concat_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@cons Z) ((Znth i l1 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l1)))
.

Definition array_concat_entail_wit_3 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg ret 0 (n + 0 ) ((@app Z) (l1) (((@sublist Z) (0) (0) (l2)))) )
  **  (IntArray.undef_seg ret (n + 0 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
|--
  (IntArray.seg ret 0 (n + 0 ) ((@app Z) (l1) (((@sublist Z) (0) (0) (l2)))) )
).

Definition array_concat_entail_wit_3_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
|--
  (IntArray.seg ret 0 (n + 0 ) ((@app Z) (l1) (((@sublist Z) (0) (0) (l2)))) )
.

Definition array_concat_entail_wit_4 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 ((n + i ) + 1 ) ((@app Z) (((@app Z) (l1) (((@sublist Z) (0) (i) (l2))))) (((@cons Z) ((Znth i l2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ret ((n + i ) + 1 ) (n + m ) )
  **  (IntArray.full b m l2 )
  **  (IntArray.full a n l1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg ret 0 (n + (i + 1 ) ) ((@app Z) (l1) (((@sublist Z) (0) ((i + 1 )) (l2)))) )
  **  (IntArray.undef_seg ret (n + (i + 1 ) ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 ((n + i ) + 1 ) ((@app Z) (((@app Z) (l1) (((@sublist Z) (0) (i) (l2))))) (((@cons Z) ((Znth i l2 0)) ((@nil Z))))) )
|--
  (IntArray.seg ret 0 (n + (i + 1 ) ) ((@app Z) (l1) (((@sublist Z) (0) ((i + 1 )) (l2)))) )
).

Definition array_concat_entail_wit_4_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 ((n + i ) + 1 ) ((@app Z) (((@app Z) (l1) (((@sublist Z) (0) (i) (l2))))) (((@cons Z) ((Znth i l2 0)) ((@nil Z))))) )
|--
  (IntArray.seg ret 0 (n + (i + 1 ) ) ((@app Z) (l1) (((@sublist Z) (0) ((i + 1 )) (l2)))) )
.

Definition array_concat_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.undef_seg ret (n + i ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
  **  (IntArray.full ret (n + m ) ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  TT && emp 
|--
  “ (((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) = ((@app Z) (l1) (l2))) ”
  &&  emp
).

Definition array_concat_return_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) = ((@app Z) (l1) (l2)))
.

Definition array_concat_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i a i 0 n l1 )
  **  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full b m l2 )
.

Definition array_concat_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.full a n l1 )
  **  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full b m l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((ret + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.seg ret 0 i ((@sublist Z) (0) (i) (l1)) )
  **  (IntArray.full b m l2 )
.

Definition array_concat_partial_solve_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.undef_seg ret (n + i ) (n + m ) )
  **  (IntArray.full a n l1 )
  **  (IntArray.full b m l2 )
|--
  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i l2 0))
  **  (IntArray.missing_i b i 0 m l2 )
  **  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.undef_seg ret (n + i ) (n + m ) )
  **  (IntArray.full a n l1 )
.

Definition array_concat_partial_solve_wit_4 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.full b m l2 )
  **  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.undef_seg ret (n + i ) (n + m ) )
  **  (IntArray.full a n l1 )
|--
  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((ret + ((n + i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ret ((n + i ) + 1 ) (n + m ) )
  **  (IntArray.full b m l2 )
  **  (IntArray.seg ret 0 (n + i ) ((@app Z) (l1) (((@sublist Z) (0) (i) (l2)))) )
  **  (IntArray.full a n l1 )
.

(*----- Function array_swap -----*)

Definition array_swap_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (((@Zlength Z) (l2)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l1 )
  **  (IntArray.full b n l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_swap_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full b n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))))) )
  **  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_swap_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full b n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))))) )
  **  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_swap_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full a n l1 )
  **  (IntArray.full b n l2 )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (0) (l2))) (((@sublist Z) (0) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (0) (l1))) (((@sublist Z) (0) (n) (l2)))) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (((@Zlength Z) (l2)) = n)),
  TT && emp 
|--
  “ (l1 = ((@app Z) (((@sublist Z) (0) (0) (l2))) (((@sublist Z) (0) (n) (l1))))) ”
  &&  “ (l2 = ((@app Z) (((@sublist Z) (0) (0) (l1))) (((@sublist Z) (0) (n) (l2))))) ”
  &&  emp
).

Definition array_swap_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (((@Zlength Z) (l2)) = n)),
  (l1 = ((@app Z) (((@sublist Z) (0) (0) (l2))) (((@sublist Z) (0) (n) (l1)))))
.

Definition array_swap_entail_wit_1_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (((@Zlength Z) (l2)) = n)),
  (l2 = ((@app Z) (((@sublist Z) (0) (0) (l1))) (((@sublist Z) (0) (n) (l2)))))
.

Definition array_swap_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full b n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))))) )
  **  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (IntArray.full a n ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l2))) (((@sublist Z) ((i + 1 )) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l1))) (((@sublist Z) ((i + 1 )) (n) (l2)))) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  TT && emp 
|--
  “ (((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))))) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l1))) (((@sublist Z) ((i + 1 )) (n) (l2))))) ”
  &&  “ (((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l2))) (((@sublist Z) ((i + 1 )) (n) (l1))))) ”
  &&  emp
).

Definition array_swap_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))))) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l1))) (((@sublist Z) ((i + 1 )) (n) (l2)))))
.

Definition array_swap_entail_wit_2_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l2))) (((@sublist Z) ((i + 1 )) (n) (l1)))))
.

Definition array_swap_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
|--
  (IntArray.full a n l2 )
  **  (IntArray.full b n l1 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) = l2) ”
  &&  “ (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) = l1) ”
  &&  emp
).

Definition array_swap_return_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) = l2)
.

Definition array_swap_return_wit_1_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) = l1)
.

Definition array_swap_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) 0))
  **  (IntArray.missing_i a i 0 n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
.

Definition array_swap_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0))
  **  (IntArray.missing_i b i 0 n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
  **  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
.

Definition array_swap_partial_solve_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
  **  (IntArray.full a n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a i 0 n ((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
.

Definition array_swap_partial_solve_wit_4 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l1)) = n)) (PreH7 : (((@Zlength Z) (l2)) = n)),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) )
  **  (IntArray.full b n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l2)) = n) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i b i 0 n ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) )
  **  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i ((@app Z) (((@sublist Z) (0) (i) (l1))) (((@sublist Z) (i) (n) (l2)))) 0)) (((@app Z) (((@sublist Z) (0) (i) (l2))) (((@sublist Z) (i) (n) (l1)))))) )
.

(*----- Function array_vector_sum -----*)

Definition array_vector_sum_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full ret n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_vector_sum_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.seg ret 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_vector_sum_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.seg ret 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_vector_sum_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full ret n )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  (UIntArray.seg ret 0 0 l3 )
  **  (UIntArray.undef_seg ret 0 n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition array_vector_sum_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = ((Znth k l1 0) + (Znth k l2 0) )))
.

Definition array_vector_sum_entail_wit_1_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition array_vector_sum_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.seg ret 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
|--
  EX (l3_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l3_2 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  (UIntArray.seg ret 0 (i + 1 ) l3_2 )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition array_vector_sum_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth k l1 0) + (Znth k l2 0) )))
.

Definition array_vector_sum_entail_wit_2_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (((@Zlength Z) (((@app Z) (l3) (((@cons Z) (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 ))
.

Definition array_vector_sum_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
|--
  EX (l3_2: (@list Z)) ,
  “ (((@Zlength Z) (l3_2)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3_2 0) = ((Znth i_2 l1 0) + (Znth i_2 l2 0) ))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full ret n l3_2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  TT && emp 
|--
  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3 0) = ((Znth i_2 l1 0) + (Znth i_2 l2 0) ))) ”
  &&  emp
).

Definition array_vector_sum_return_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3 0) = ((Znth i_2 l1 0) + (Znth i_2 l2 0) )))
.

Definition array_vector_sum_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> (Znth i l1 0))
  **  (UIntArray.missing_i a i 0 n l1 )
  **  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full b n l2 )
.

Definition array_vector_sum_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.full a n l1 )
  **  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full b n l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt  |-> (Znth i l2 0))
  **  (UIntArray.missing_i b i 0 n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
.

Definition array_vector_sum_partial_solve_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (ret: Z) (a: Z) (b: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) )))),
  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg ret 0 i l3 )
  **  (UIntArray.undef_seg ret i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) + (Znth k l2 0) ))) ”
  &&  (((ret + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg ret 0 i l3 )
.

(*----- Function pointwise_mul -----*)

Definition pointwise_mul_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full c n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pointwise_mul_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.seg c 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition pointwise_mul_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.seg c 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pointwise_mul_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.undef_full c n )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  (UIntArray.seg c 0 0 l3 )
  **  (UIntArray.undef_seg c 0 n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition pointwise_mul_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = ((Znth k l1 0) * (Znth k l2 0) )))
.

Definition pointwise_mul_entail_wit_1_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l1 0)) /\ ((Znth i l1 0) < 100)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l2 0)) /\ ((Znth i l2 0) < 100)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition pointwise_mul_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.seg c 0 (i + 1 ) ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
|--
  EX (l3_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l3_2 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  (UIntArray.seg c 0 (i + 1 ) l3_2 )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition pointwise_mul_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth k l1 0) * (Znth k l2 0) )))
.

Definition pointwise_mul_entail_wit_2_split_goal_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (((@Zlength Z) (((@app Z) (l3) (((@cons Z) (((Znth i l1 0) * (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 ))
.

Definition pointwise_mul_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
|--
  EX (l3_2: (@list Z)) ,
  “ (((@Zlength Z) (l3_2)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3_2 0) = ((Znth i_2 l1 0) * (Znth i_2 l2 0) ))) ”
  &&  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full c n l3_2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  TT && emp 
|--
  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3 0) = ((Znth i_2 l1 0) * (Znth i_2 l2 0) ))) ”
  &&  emp
).

Definition pointwise_mul_return_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l3 0) = ((Znth i_2 l1 0) * (Znth i_2 l2 0) )))
.

Definition pointwise_mul_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.full b n l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> (Znth i l1 0))
  **  (UIntArray.missing_i a i 0 n l1 )
  **  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full b n l2 )
.

Definition pointwise_mul_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.full a n l1 )
  **  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full b n l2 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt  |-> (Znth i l2 0))
  **  (UIntArray.missing_i b i 0 n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
.

Definition pointwise_mul_partial_solve_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (a: Z) (b: Z) (c: Z) (n: Z) (l3: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Z) (l3)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) )))),
  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg c 0 i l3 )
  **  (UIntArray.undef_seg c i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (((@Zlength Z) (l3)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l1 0)) /\ ((Znth k l1 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l2 0)) /\ ((Znth k l2 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l3 0) = ((Znth k l1 0) * (Znth k l2 0) ))) ”
  &&  (((c + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full b n l2 )
  **  (UIntArray.full a n l1 )
  **  (UIntArray.seg c 0 i l3 )
.

(*----- Function array_max -----*)

Definition array_max_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (0 <= (Znth i l 0)))),
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition array_max_safety_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (0 <= (Znth i l 0)))),
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_safety_wit_3 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (0 <= (Znth i l 0)))),
  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_max_safety_wit_4 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
  **  ((( &( "max" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_max_safety_wit_5 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
  **  ((( &( "max" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_safety_wit_6 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
  **  ((( &( "max" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_max_safety_wit_7 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
  **  ((( &( "max" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_entail_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (0 <= (Znth i l 0)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0))) ”
  &&  “ ((0 = 0) -> ((-1) = (-1))) ”
  &&  “ ((0 < 0) -> (exists (k : Z), (((0 <= k) /\ (k < 0)) /\ ((-1) = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) <= (-1))))) ”
  &&  (IntArray.full a n l )
.

Definition array_max_entail_wit_2_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0))) ”
  &&  “ (((i + 1 ) = 0) -> ((Znth i l 0) = (-1))) ”
  &&  “ ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth i l 0) = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= (Znth i l 0))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth i l 0) = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= (Znth i l 0))))) ”
  &&  emp
).

Definition array_max_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth i l 0) = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= (Znth i l 0)))))
.

Definition array_max_entail_wit_2_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0))) ”
  &&  “ (((i + 1 ) = 0) -> (v = (-1))) ”
  &&  “ ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= v)))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= v)))) ”
  &&  emp
).

Definition array_max_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  ((0 < (i + 1 )) -> (exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) <= v))))
.

Definition array_max_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH7 : ((i = 0) -> (v = (-1)))) (PreH8 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
|--
  “ ((n = 0) -> (v = (-1))) ”
  &&  “ ((0 < n) -> (exists (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) /\ (v = (Znth i_2 l 0))) /\ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l 0) <= v)))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH7 : ((i = 0) -> (v = (-1)))) (PreH8 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  TT && emp 
|--
  “ ((0 < n) -> (exists (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) /\ (v = (Znth i_2 l 0))) /\ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l 0) <= v)))) ”
  &&  emp
).

Definition array_max_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH7 : ((i = 0) -> (v = (-1)))) (PreH8 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  ((0 < n) -> (exists (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) /\ (v = (Znth i_2 l 0))) /\ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l 0) <= v))))
.

Definition array_max_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH7 : ((i = 0) -> (v = (-1)))) (PreH8 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0))) ”
  &&  “ ((i = 0) -> (v = (-1))) ”
  &&  “ ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Definition array_max_partial_solve_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z)  (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0)))) (PreH8 : ((i = 0) -> (v = (-1)))) (PreH9 : ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v))))),
  (IntArray.full a n l )
|--
  “ ((Znth i l 0) > v) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (0 <= (Znth k l 0))) ”
  &&  “ ((i = 0) -> (v = (-1))) ”
  &&  “ ((0 < i) -> (exists (k : Z), (((0 <= k) /\ (k < i)) /\ (v = (Znth k l 0))) /\ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) <= v)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

(*----- Function memset -----*)

Definition memset_safety_wit_1 :=
forall (a: Z) (n: Z) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.undef_full a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memset_safety_wit_2 :=
forall (a: Z) (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (l) (((@cons Z) (value) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memset_safety_wit_3 :=
forall (a: Z) (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (l) (((@cons Z) (value) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memset_entail_wit_1 :=
(
forall (a: Z) (n: Z) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.undef_full a n )
|--
  EX (l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = value)) ”
  &&  (IntArray.seg a 0 0 l )
  **  (IntArray.undef_seg a 0 n )
) \/
(
forall (n: Z) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = value)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition memset_entail_wit_1_split_goal_1 :=
forall (n: Z) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = value))
.

Definition memset_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition memset_entail_wit_2 :=
(
forall (a: Z) (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (l) (((@cons Z) (value) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
|--
  EX (l_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l_2 0) = value)) ”
  &&  (IntArray.seg a 0 (i + 1 ) l_2 )
  **  (IntArray.undef_seg a (i + 1 ) n )
) \/
(
forall (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l) (((@cons Z) (value) ((@nil Z))))) 0) = value)) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (value) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition memset_entail_wit_2_split_goal_1 :=
forall (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (l) (((@cons Z) (value) ((@nil Z))))) 0) = value))
.

Definition memset_entail_wit_2_split_goal_2 :=
forall (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (((@Zlength Z) (((@app Z) (l) (((@cons Z) (value) ((@nil Z))))))) = (i + 1 ))
.

Definition memset_return_wit_1 :=
(
forall (a: Z) (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (IntArray.seg a 0 i l )
  **  (IntArray.undef_seg a i n )
|--
  EX (l_2: (@list Z)) ,
  “ (((@Zlength Z) (l_2)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l_2 0) = value)) ”
  &&  (IntArray.full a n l_2 )
) \/
(
forall (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  TT && emp 
|--
  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l 0) = value)) ”
  &&  emp
).

Definition memset_return_wit_1_split_goal_1 :=
forall (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l 0) = value))
.

Definition memset_partial_solve_wit_1 :=
forall (a: Z) (n: Z) (value: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Z) (l)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value))),
  (IntArray.seg a 0 i l )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = value)) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.seg a 0 i l )
.

(*----- Function array_to_list -----*)

Definition array_to_list_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Ptr  |->_)
  **  ((( &( "head" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_to_list_safety_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Ptr  |->_)
  **  ((( &( "head" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_to_list_safety_wit_3 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Ptr  |->_)
  **  ((( &( "head" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_to_list_safety_wit_4 :=
forall (l: (@list Z)) (a: Z) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (n <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> (Znth 0 l 0))
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Ptr  |-> retval)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_to_list_safety_wit_5 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (0 < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> (Znth i l 0))
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "tail" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_to_list_safety_wit_6 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (0 < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> (Znth i l 0))
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "tail" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_to_list_entail_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (n <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> (Znth 0 l 0))
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full a n l )
|--
  EX (v: Z) ,
  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (v = ((@Znth Z) ((1 - 1 )) (l) (0))) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg retval retval ((@sublist Z) (0) ((1 - 1 )) (l)) )
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (n <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((1 - 1 )) (l)) = (@nil Z)) ”
  &&  emp
).

Definition array_to_list_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (n <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (((@sublist Z) (0) ((1 - 1 )) (l)) = (@nil Z))
.

Definition array_to_list_entail_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (0 < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> (Znth i l 0))
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full a n l )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  EX (v_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (v_2 = ((@Znth Z) (((i + 1 ) - 1 )) (l) (0))) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head retval ((@sublist Z) (0) (((i + 1 ) - 1 )) (l)) )
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head <> 0)) (PreH9 : (tail <> 0)) (PreH10 : (0 < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ ((Znth i l 0) = ((@Znth Z) (((i + 1 ) - 1 )) (l) (0))) ”
  &&  “ ((Znth i l 0) = ((@Znth Z) (((i + 1 ) - 1 )) (l) (0))) ”
  &&  (sllseg head retval ((@sublist Z) (0) (((i + 1 ) - 1 )) (l)) )
).

Definition array_to_list_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head <> 0)) (PreH9 : (tail <> 0)) (PreH10 : (0 < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ ((Znth i l 0) = ((@Znth Z) (((i + 1 ) - 1 )) (l) (0))) ”
.

Definition array_to_list_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head <> 0)) (PreH9 : (tail <> 0)) (PreH10 : (0 < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ ((Znth i l 0) = ((@Znth Z) (((i + 1 ) - 1 )) (l) (0))) ”
.

Definition array_to_list_entail_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (retval: Z) (retval_next: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head <> 0)) (PreH9 : (tail <> 0)) (PreH10 : (0 < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  (sllseg head retval ((@sublist Z) (0) (((i + 1 ) - 1 )) (l)) )
.

Definition array_to_list_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (0 < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
  **  (IntArray.full a n l )
|--
  (sll head l )
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (0 < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  EX (x: Z)  (l0: (@list Z))  (y: Z) ,
  “ (head <> 0) ”
  &&  “ (l = ((@cons Z) (x) (l0))) ”
  &&  (sll y l0 )
  **  ((&((head)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((head)  # "list" ->ₛ "data")) # Int  |-> x)
).

Definition array_to_list_return_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (IntArray.full a n l )
|--
  (sll 0 l )
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  TT && emp 
|--
  “ (l = (@nil Z)) ”
  &&  emp
).

Definition array_to_list_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (l = (@nil Z))
.

Definition array_to_list_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (IntArray.full a n l )
|--
  “ (n <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i a 0 0 n l )
.

Definition array_to_list_partial_solve_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (IntArray.full a n l )
|--
  “ ((Znth 0 l 0) = (Znth 0 l 0)) ”
  &&  “ (n <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full a n l )
.

Definition array_to_list_partial_solve_wit_3 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (0 < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
  **  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (tail <> 0) ”
  &&  “ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (v = ((@Znth Z) ((i - 1 )) (l) (0))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
.

Definition array_to_list_partial_solve_wit_4 :=
forall (l: (@list Z)) (a: Z) (n: Z) (v: Z) (i: Z) (head: Z) (tail: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (0 < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Z) ((i - 1 )) (l) (0)))),
  (IntArray.full a n l )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
|--
  “ ((Znth i l 0) = (Znth i l 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (tail <> 0) ”
  &&  “ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (v = ((@Znth Z) ((i - 1 )) (l) (0))) ”
  &&  (IntArray.full a n l )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  (sllseg head tail ((@sublist Z) (0) ((i - 1 )) (l)) )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1.
Axiom proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2.
Axiom proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3.
Axiom proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4.
Axiom proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1.
Axiom proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2.
Axiom proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1.
Axiom proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1.
Axiom proof_of_array_copy1_safety_wit_1 : array_copy1_safety_wit_1.
Axiom proof_of_array_copy1_safety_wit_2 : array_copy1_safety_wit_2.
Axiom proof_of_array_copy1_safety_wit_3 : array_copy1_safety_wit_3.
Axiom proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1.
Axiom proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2.
Axiom proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1.
Axiom proof_of_array_copy1_partial_solve_wit_1 : array_copy1_partial_solve_wit_1.
Axiom proof_of_array_copy1_partial_solve_wit_2 : array_copy1_partial_solve_wit_2.
Axiom proof_of_array_concat_safety_wit_1 : array_concat_safety_wit_1.
Axiom proof_of_array_concat_safety_wit_2 : array_concat_safety_wit_2.
Axiom proof_of_array_concat_safety_wit_3 : array_concat_safety_wit_3.
Axiom proof_of_array_concat_safety_wit_4 : array_concat_safety_wit_4.
Axiom proof_of_array_concat_safety_wit_5 : array_concat_safety_wit_5.
Axiom proof_of_array_concat_safety_wit_6 : array_concat_safety_wit_6.
Axiom proof_of_array_concat_safety_wit_7 : array_concat_safety_wit_7.
Axiom proof_of_array_concat_entail_wit_1 : array_concat_entail_wit_1.
Axiom proof_of_array_concat_entail_wit_2 : array_concat_entail_wit_2.
Axiom proof_of_array_concat_entail_wit_3 : array_concat_entail_wit_3.
Axiom proof_of_array_concat_entail_wit_4 : array_concat_entail_wit_4.
Axiom proof_of_array_concat_return_wit_1 : array_concat_return_wit_1.
Axiom proof_of_array_concat_partial_solve_wit_1 : array_concat_partial_solve_wit_1.
Axiom proof_of_array_concat_partial_solve_wit_2 : array_concat_partial_solve_wit_2.
Axiom proof_of_array_concat_partial_solve_wit_3 : array_concat_partial_solve_wit_3.
Axiom proof_of_array_concat_partial_solve_wit_4 : array_concat_partial_solve_wit_4.
Axiom proof_of_array_swap_safety_wit_1 : array_swap_safety_wit_1.
Axiom proof_of_array_swap_safety_wit_2 : array_swap_safety_wit_2.
Axiom proof_of_array_swap_safety_wit_3 : array_swap_safety_wit_3.
Axiom proof_of_array_swap_entail_wit_1 : array_swap_entail_wit_1.
Axiom proof_of_array_swap_entail_wit_2 : array_swap_entail_wit_2.
Axiom proof_of_array_swap_return_wit_1 : array_swap_return_wit_1.
Axiom proof_of_array_swap_partial_solve_wit_1 : array_swap_partial_solve_wit_1.
Axiom proof_of_array_swap_partial_solve_wit_2 : array_swap_partial_solve_wit_2.
Axiom proof_of_array_swap_partial_solve_wit_3 : array_swap_partial_solve_wit_3.
Axiom proof_of_array_swap_partial_solve_wit_4 : array_swap_partial_solve_wit_4.
Axiom proof_of_array_vector_sum_safety_wit_1 : array_vector_sum_safety_wit_1.
Axiom proof_of_array_vector_sum_safety_wit_2 : array_vector_sum_safety_wit_2.
Axiom proof_of_array_vector_sum_safety_wit_3 : array_vector_sum_safety_wit_3.
Axiom proof_of_array_vector_sum_entail_wit_1 : array_vector_sum_entail_wit_1.
Axiom proof_of_array_vector_sum_entail_wit_2 : array_vector_sum_entail_wit_2.
Axiom proof_of_array_vector_sum_return_wit_1 : array_vector_sum_return_wit_1.
Axiom proof_of_array_vector_sum_partial_solve_wit_1 : array_vector_sum_partial_solve_wit_1.
Axiom proof_of_array_vector_sum_partial_solve_wit_2 : array_vector_sum_partial_solve_wit_2.
Axiom proof_of_array_vector_sum_partial_solve_wit_3 : array_vector_sum_partial_solve_wit_3.
Axiom proof_of_pointwise_mul_safety_wit_1 : pointwise_mul_safety_wit_1.
Axiom proof_of_pointwise_mul_safety_wit_2 : pointwise_mul_safety_wit_2.
Axiom proof_of_pointwise_mul_safety_wit_3 : pointwise_mul_safety_wit_3.
Axiom proof_of_pointwise_mul_entail_wit_1 : pointwise_mul_entail_wit_1.
Axiom proof_of_pointwise_mul_entail_wit_2 : pointwise_mul_entail_wit_2.
Axiom proof_of_pointwise_mul_return_wit_1 : pointwise_mul_return_wit_1.
Axiom proof_of_pointwise_mul_partial_solve_wit_1 : pointwise_mul_partial_solve_wit_1.
Axiom proof_of_pointwise_mul_partial_solve_wit_2 : pointwise_mul_partial_solve_wit_2.
Axiom proof_of_pointwise_mul_partial_solve_wit_3 : pointwise_mul_partial_solve_wit_3.
Axiom proof_of_array_max_safety_wit_1 : array_max_safety_wit_1.
Axiom proof_of_array_max_safety_wit_2 : array_max_safety_wit_2.
Axiom proof_of_array_max_safety_wit_3 : array_max_safety_wit_3.
Axiom proof_of_array_max_safety_wit_4 : array_max_safety_wit_4.
Axiom proof_of_array_max_safety_wit_5 : array_max_safety_wit_5.
Axiom proof_of_array_max_safety_wit_6 : array_max_safety_wit_6.
Axiom proof_of_array_max_safety_wit_7 : array_max_safety_wit_7.
Axiom proof_of_array_max_entail_wit_1 : array_max_entail_wit_1.
Axiom proof_of_array_max_entail_wit_2_1 : array_max_entail_wit_2_1.
Axiom proof_of_array_max_entail_wit_2_2 : array_max_entail_wit_2_2.
Axiom proof_of_array_max_return_wit_1 : array_max_return_wit_1.
Axiom proof_of_array_max_partial_solve_wit_1 : array_max_partial_solve_wit_1.
Axiom proof_of_array_max_partial_solve_wit_2 : array_max_partial_solve_wit_2.
Axiom proof_of_memset_safety_wit_1 : memset_safety_wit_1.
Axiom proof_of_memset_safety_wit_2 : memset_safety_wit_2.
Axiom proof_of_memset_safety_wit_3 : memset_safety_wit_3.
Axiom proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Axiom proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Axiom proof_of_memset_return_wit_1 : memset_return_wit_1.
Axiom proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1.
Axiom proof_of_array_to_list_safety_wit_1 : array_to_list_safety_wit_1.
Axiom proof_of_array_to_list_safety_wit_2 : array_to_list_safety_wit_2.
Axiom proof_of_array_to_list_safety_wit_3 : array_to_list_safety_wit_3.
Axiom proof_of_array_to_list_safety_wit_4 : array_to_list_safety_wit_4.
Axiom proof_of_array_to_list_safety_wit_5 : array_to_list_safety_wit_5.
Axiom proof_of_array_to_list_safety_wit_6 : array_to_list_safety_wit_6.
Axiom proof_of_array_to_list_entail_wit_1 : array_to_list_entail_wit_1.
Axiom proof_of_array_to_list_entail_wit_2 : array_to_list_entail_wit_2.
Axiom proof_of_array_to_list_return_wit_1 : array_to_list_return_wit_1.
Axiom proof_of_array_to_list_return_wit_2 : array_to_list_return_wit_2.
Axiom proof_of_array_to_list_partial_solve_wit_1 : array_to_list_partial_solve_wit_1.
Axiom proof_of_array_to_list_partial_solve_wit_2 : array_to_list_partial_solve_wit_2.
Axiom proof_of_array_to_list_partial_solve_wit_3 : array_to_list_partial_solve_wit_3.
Axiom proof_of_array_to_list_partial_solve_wit_4 : array_to_list_partial_solve_wit_4.

End VC_Correct.
