From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.

Module Specs.
Module check_dict_case.
Definition default : naive_C_Rules.Spec ([ *  * i8; i32], i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i8; i32], i32)%ctype
  (fun '((_ as keys), (_ as dict_size)) =>
  (“ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  (CharPtrArray2.full keys dict_size rows )))
  (fun '((_ as keys), (_ as dict_size)) retval =>
  ((CharPtrArray2.full keys dict_size rows )))
  F.
End check_dict_case.
End Specs.

Module FnPtrSpec.
Module check_dict_case.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_dict_case" ) ) Specs.check_dict_case.default.
End check_dict_case.
End FnPtrSpec.

(*----- Function check_dict_case -----*)

Definition check_dict_case_safety_wit_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (0 <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH5 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "isupper" ) )) # Int  |->_)
  **  ((( &( "islower" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_2 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (0 <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH5 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "islower" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_3 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (0 <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH5 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "isupper" ) )) # Int  |-> 0)
  **  ((( &( "islower" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_4 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (dict_size = 0)) (PreH2 : (0 <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH6 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "isupper" ) )) # Int  |-> 0)
  **  ((( &( "islower" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_5 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (dict_size <> 0)) (PreH2 : (0 <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH6 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "isupper" ) )) # Int  |-> 0)
  **  ((( &( "islower" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_6 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH7 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH8 : (0 <= islower)) (PreH9 : (islower <= 1)) (PreH10 : (0 <= isupper)) (PreH11 : (isupper <= 1)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_7 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH3 : (0 <= k)) (PreH4 : (k < dict_size)) (PreH5 : (0 <= dict_size)) (PreH6 : (dict_size <= 100)) (PreH7 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH9 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH10 : (0 <= islower)) (PreH11 : (islower <= 1)) (PreH12 : (0 <= isupper)) (PreH13 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_8 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH4 : (0 <= k)) (PreH5 : (k < dict_size)) (PreH6 : (0 <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH10 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH11 : (0 <= islower)) (PreH12 : (islower <= 1)) (PreH13 : (0 <= isupper)) (PreH14 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition check_dict_case_safety_wit_9 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition check_dict_case_safety_wit_10 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH6 : (0 <= k)) (PreH7 : (k < dict_size)) (PreH8 : (0 <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH12 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH13 : (0 <= islower)) (PreH14 : (islower <= 1)) (PreH15 : (0 <= isupper)) (PreH16 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition check_dict_case_safety_wit_11 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH6 : (0 <= k)) (PreH7 : (k < dict_size)) (PreH8 : (0 <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH12 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH13 : (0 <= islower)) (PreH14 : (islower <= 1)) (PreH15 : (0 <= isupper)) (PreH16 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (122 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 122) ”
.

Definition check_dict_case_safety_wit_12 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (122 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 122) ”
.

Definition check_dict_case_safety_wit_13 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_14 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_15 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_16 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_17 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition check_dict_case_safety_wit_18 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition check_dict_case_safety_wit_19 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_20 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_21 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition check_dict_case_safety_wit_22 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition check_dict_case_safety_wit_23 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_24 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_25 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_safety_wit_26 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition check_dict_case_safety_wit_27 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition check_dict_case_safety_wit_28 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_29 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_30 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (122 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 122) ”
.

Definition check_dict_case_safety_wit_31 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH12 : (0 <= k)) (PreH13 : (k < dict_size)) (PreH14 : (0 <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH18 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH19 : (0 <= islower)) (PreH20 : (islower <= 1)) (PreH21 : (0 <= isupper)) (PreH22 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ False ”
.

Definition check_dict_case_safety_wit_32 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH12 : (0 <= k)) (PreH13 : (k < dict_size)) (PreH14 : (0 <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH18 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH19 : (0 <= islower)) (PreH20 : (islower <= 1)) (PreH21 : (0 <= isupper)) (PreH22 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_safety_wit_33 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((1 + islower ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 + islower )) ”
.

Definition check_dict_case_safety_wit_34 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH12 : (0 <= k)) (PreH13 : (k < dict_size)) (PreH14 : (0 <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH18 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH19 : (0 <= islower)) (PreH20 : (islower <= 1)) (PreH21 : (0 <= isupper)) (PreH22 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((isupper + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (isupper + 1 )) ”
.

Definition check_dict_case_safety_wit_35 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH12 : (0 <= k)) (PreH13 : (k < dict_size)) (PreH14 : (0 <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH18 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH19 : (0 <= islower)) (PreH20 : (islower <= 1)) (PreH21 : (0 <= isupper)) (PreH22 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_dict_case_safety_wit_36 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_dict_case_safety_wit_37 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_38 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_dict_case_safety_wit_39 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition check_dict_case_safety_wit_39_split_goal_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition check_dict_case_safety_wit_39_split_goal_2 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_dict_case_safety_wit_40 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> 1)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_safety_wit_41 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition check_dict_case_safety_wit_41_split_goal_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition check_dict_case_safety_wit_41_split_goal_2 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_dict_case_safety_wit_42 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "key" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> 1)
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_safety_wit_43 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= islower)) (PreH4 : (islower <= 1)) (PreH5 : (0 <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition check_dict_case_safety_wit_44 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= islower)) (PreH4 : (islower <= 1)) (PreH5 : (0 <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_safety_wit_45 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (k >= dict_size)) (PreH2 : (0 <= k)) (PreH3 : (k <= dict_size)) (PreH4 : (0 <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH8 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH9 : (0 <= islower)) (PreH10 : (islower <= 1)) (PreH11 : (0 <= isupper)) (PreH12 : (isupper <= 1)),
  ((( &( "dict_size" ) )) # Int  |-> dict_size)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "islower" ) )) # Int  |-> islower)
  **  ((( &( "isupper" ) )) # Int  |-> isupper)
  **  (CharPtrArray2.full keys dict_size rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_dict_case_entail_wit_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (dict_size <> 0)) (PreH2 : (0 <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH6 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (k < dict_size)) (PreH2 : (0 <= k)) (PreH3 : (k <= dict_size)) (PreH4 : (0 <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH8 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH9 : (0 <= islower)) (PreH10 : (islower <= 1)) (PreH11 : (0 <= isupper)) (PreH12 : (isupper <= 1)),
  (CharPtrArray2.full keys dict_size rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (k < dict_size)) (PreH2 : (0 <= k)) (PreH3 : (k <= dict_size)) (PreH4 : (0 <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH8 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH9 : (0 <= islower)) (PreH10 : (islower <= 1)) (PreH11 : (0 <= isupper)) (PreH12 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth k rows inhabitant))) (Znth k rows inhabitant) )
|--
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
).

Definition check_dict_case_entail_wit_2_split_goal_spatial :=
forall (rows: (@list (@list Z))) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (k < dict_size)) (PreH2 : (0 <= k)) (PreH3 : (k <= dict_size)) (PreH4 : (0 <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH8 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH9 : (0 <= islower)) (PreH10 : (islower <= 1)) (PreH11 : (0 <= isupper)) (PreH12 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth k rows inhabitant))) (Znth k rows inhabitant) )
|--
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
.

Definition check_dict_case_entail_wit_3 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH7 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH8 : (0 <= islower)) (PreH9 : (islower <= 1)) (PreH10 : (0 <= isupper)) (PreH11 : (isupper <= 1)),
  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
|--
  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
.

Definition check_dict_case_entail_wit_4 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH7 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH8 : (0 <= islower)) (PreH9 : (islower <= 1)) (PreH10 : (0 <= isupper)) (PreH11 : (isupper <= 1)),
  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
|--
  “ (0 <= 0) ”
  &&  “ (0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH7 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH8 : (0 <= islower)) (PreH9 : (islower <= 1)) (PreH10 : (0 <= isupper)) (PreH11 : (isupper <= 1)),
  TT && emp 
|--
  “ (0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition check_dict_case_entail_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH7 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH8 : (0 <= islower)) (PreH9 : (islower <= 1)) (PreH10 : (0 <= isupper)) (PreH11 : (isupper <= 1)),
  (0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))
.

Definition check_dict_case_entail_wit_5_1 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (dict_size: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  TT && emp 
|--
  “ ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition check_dict_case_entail_wit_5_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (dict_size: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))
.

Definition check_dict_case_entail_wit_5_2 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (dict_size: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  TT && emp 
|--
  “ ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition check_dict_case_entail_wit_5_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (dict_size: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) <> 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  ((i + 1 ) < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))
.

Definition check_dict_case_entail_wit_6 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH4 : (0 <= k)) (PreH5 : (k < dict_size)) (PreH6 : (0 <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH10 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH11 : (0 <= islower)) (PreH12 : (islower <= 1)) (PreH13 : (0 <= isupper)) (PreH14 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH4 : (0 <= k)) (PreH5 : (k < dict_size)) (PreH6 : (0 <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH10 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH11 : (0 <= islower)) (PreH12 : (islower <= 1)) (PreH13 : (0 <= isupper)) (PreH14 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_entail_wit_6_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH4 : (0 <= k)) (PreH5 : (k < dict_size)) (PreH6 : (0 <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH10 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH11 : (0 <= islower)) (PreH12 : (islower <= 1)) (PreH13 : (0 <= isupper)) (PreH14 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_entail_wit_7 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= k)) (PreH2 : (k < dict_size)) (PreH3 : (0 <= islower)) (PreH4 : (islower <= 1)) (PreH5 : (0 <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))),
  (CharPtrArray2.full keys dict_size rows )
|--
  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (k >= dict_size)) (PreH2 : (0 <= k)) (PreH3 : (k <= dict_size)) (PreH4 : (0 <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH8 : forall (r : Z), forall (i : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH9 : (0 <= islower)) (PreH10 : (islower <= 1)) (PreH11 : (0 <= isupper)) (PreH12 : (isupper <= 1)),
  (CharPtrArray2.full keys dict_size rows )
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_return_wit_2_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((isupper + 1 ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH9 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH10 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH13 : (0 <= k)) (PreH14 : (k < dict_size)) (PreH15 : (0 <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH19 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH20 : (0 <= islower)) (PreH21 : (islower <= 1)) (PreH22 : (0 <= isupper)) (PreH23 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_return_wit_3_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((1 + islower ) = 2)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_4 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_return_wit_4_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_5 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_return_wit_5_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) < 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_6 :=
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
) \/
(
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
).

Definition check_dict_case_return_wit_6_split_goal_spatial :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_return_wit_7 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z)  (PreH1 : (dict_size = 0)) (PreH2 : (0 <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0)))) (PreH6 : forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0))),
  (CharPtrArray2.full keys dict_size rows )
|--
  (CharPtrArray2.full keys dict_size rows )
.

Definition check_dict_case_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH3 : (0 <= k)) (PreH4 : (k < dict_size)) (PreH5 : (0 <= dict_size)) (PreH6 : (dict_size <= 100)) (PreH7 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH9 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH10 : (0 <= islower)) (PreH11 : (islower <= 1)) (PreH12 : (0 <= isupper)) (PreH13 : (isupper <= 1)),
  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH4 : (0 <= k)) (PreH5 : (k < dict_size)) (PreH6 : (0 <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH10 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH11 : (0 <= islower)) (PreH12 : (islower <= 1)) (PreH13 : (0 <= isupper)) (PreH14 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH5 : (0 <= k)) (PreH6 : (k < dict_size)) (PreH7 : (0 <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH11 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH12 : (0 <= islower)) (PreH13 : (islower <= 1)) (PreH14 : (0 <= isupper)) (PreH15 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH6 : (0 <= k)) (PreH7 : (k < dict_size)) (PreH8 : (0 <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH12 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH13 : (0 <= islower)) (PreH14 : (islower <= 1)) (PreH15 : (0 <= isupper)) (PreH16 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH6 : (0 <= k)) (PreH7 : (k < dict_size)) (PreH8 : (0 <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH12 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH13 : (0 <= islower)) (PreH14 : (islower <= 1)) (PreH15 : (0 <= isupper)) (PreH16 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH7 : (0 <= k)) (PreH8 : (k < dict_size)) (PreH9 : (0 <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH13 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH14 : (0 <= islower)) (PreH15 : (islower <= 1)) (PreH16 : (0 <= isupper)) (PreH17 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH8 : (0 <= k)) (PreH9 : (k < dict_size)) (PreH10 : (0 <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH14 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH15 : (0 <= islower)) (PreH16 : (islower <= 1)) (PreH17 : (0 <= isupper)) (PreH18 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_11 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH9 : (0 <= k)) (PreH10 : (k < dict_size)) (PreH11 : (0 <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH15 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH16 : (0 <= islower)) (PreH17 : (islower <= 1)) (PreH18 : (0 <= isupper)) (PreH19 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_12 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH10 : (0 <= k)) (PreH11 : (k < dict_size)) (PreH12 : (0 <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH16 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH17 : (0 <= islower)) (PreH18 : (islower <= 1)) (PreH19 : (0 <= isupper)) (PreH20 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition check_dict_case_partial_solve_wit_13 :=
forall (rows: (@list (@list Z))) (keys: Z) (dict_size: Z) (row_ptr: Z) (i: Z) (k: Z) (islower: Z) (isupper: Z)  (PreH1 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH2 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH3 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH4 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122)) (PreH5 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97)) (PreH6 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90)) (PreH7 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65)) (PreH8 : ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))))) (PreH11 : (0 <= k)) (PreH12 : (k < dict_size)) (PreH13 : (0 <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (@list Z)) (rows)) = dict_size)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0)))) (PreH17 : forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0))) (PreH18 : (0 <= islower)) (PreH19 : (islower <= 1)) (PreH20 : (0 <= isupper)) (PreH21 : (isupper <= 1)),
  (CharArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <= 122) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 97) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) > 90) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) >= 65) ”
  &&  “ ((Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < dict_size) ”
  &&  “ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (i0 : Z), (((((0 <= r) /\ (r < dict_size)) /\ (0 <= i0)) /\ (i0 < (((@Zlength Z) (((@Znth (@list Z)) (r) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i0) (((@Znth (@list Z)) (r) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  “ (0 <= islower) ”
  &&  “ (islower <= 1) ”
  &&  “ (0 <= isupper) ”
  &&  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@Znth (@list Z)) (k) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr i 0 ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) ((@Znth (@list Z)) (k) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i keys dict_size k row_ptr rows )
  **  (((keys + (k * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.

Axiom proof_of_check_dict_case_safety_wit_1 : check_dict_case_safety_wit_1.
Axiom proof_of_check_dict_case_safety_wit_2 : check_dict_case_safety_wit_2.
Axiom proof_of_check_dict_case_safety_wit_3 : check_dict_case_safety_wit_3.
Axiom proof_of_check_dict_case_safety_wit_4 : check_dict_case_safety_wit_4.
Axiom proof_of_check_dict_case_safety_wit_5 : check_dict_case_safety_wit_5.
Axiom proof_of_check_dict_case_safety_wit_6 : check_dict_case_safety_wit_6.
Axiom proof_of_check_dict_case_safety_wit_7 : check_dict_case_safety_wit_7.
Axiom proof_of_check_dict_case_safety_wit_8 : check_dict_case_safety_wit_8.
Axiom proof_of_check_dict_case_safety_wit_9 : check_dict_case_safety_wit_9.
Axiom proof_of_check_dict_case_safety_wit_10 : check_dict_case_safety_wit_10.
Axiom proof_of_check_dict_case_safety_wit_11 : check_dict_case_safety_wit_11.
Axiom proof_of_check_dict_case_safety_wit_12 : check_dict_case_safety_wit_12.
Axiom proof_of_check_dict_case_safety_wit_13 : check_dict_case_safety_wit_13.
Axiom proof_of_check_dict_case_safety_wit_14 : check_dict_case_safety_wit_14.
Axiom proof_of_check_dict_case_safety_wit_15 : check_dict_case_safety_wit_15.
Axiom proof_of_check_dict_case_safety_wit_16 : check_dict_case_safety_wit_16.
Axiom proof_of_check_dict_case_safety_wit_17 : check_dict_case_safety_wit_17.
Axiom proof_of_check_dict_case_safety_wit_18 : check_dict_case_safety_wit_18.
Axiom proof_of_check_dict_case_safety_wit_19 : check_dict_case_safety_wit_19.
Axiom proof_of_check_dict_case_safety_wit_20 : check_dict_case_safety_wit_20.
Axiom proof_of_check_dict_case_safety_wit_21 : check_dict_case_safety_wit_21.
Axiom proof_of_check_dict_case_safety_wit_22 : check_dict_case_safety_wit_22.
Axiom proof_of_check_dict_case_safety_wit_23 : check_dict_case_safety_wit_23.
Axiom proof_of_check_dict_case_safety_wit_24 : check_dict_case_safety_wit_24.
Axiom proof_of_check_dict_case_safety_wit_25 : check_dict_case_safety_wit_25.
Axiom proof_of_check_dict_case_safety_wit_26 : check_dict_case_safety_wit_26.
Axiom proof_of_check_dict_case_safety_wit_27 : check_dict_case_safety_wit_27.
Axiom proof_of_check_dict_case_safety_wit_28 : check_dict_case_safety_wit_28.
Axiom proof_of_check_dict_case_safety_wit_29 : check_dict_case_safety_wit_29.
Axiom proof_of_check_dict_case_safety_wit_30 : check_dict_case_safety_wit_30.
Axiom proof_of_check_dict_case_safety_wit_31 : check_dict_case_safety_wit_31.
Axiom proof_of_check_dict_case_safety_wit_32 : check_dict_case_safety_wit_32.
Axiom proof_of_check_dict_case_safety_wit_33 : check_dict_case_safety_wit_33.
Axiom proof_of_check_dict_case_safety_wit_34 : check_dict_case_safety_wit_34.
Axiom proof_of_check_dict_case_safety_wit_35 : check_dict_case_safety_wit_35.
Axiom proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Axiom proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Axiom proof_of_check_dict_case_safety_wit_38 : check_dict_case_safety_wit_38.
Axiom proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39.
Axiom proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40.
Axiom proof_of_check_dict_case_safety_wit_41 : check_dict_case_safety_wit_41.
Axiom proof_of_check_dict_case_safety_wit_42 : check_dict_case_safety_wit_42.
Axiom proof_of_check_dict_case_safety_wit_43 : check_dict_case_safety_wit_43.
Axiom proof_of_check_dict_case_safety_wit_44 : check_dict_case_safety_wit_44.
Axiom proof_of_check_dict_case_safety_wit_45 : check_dict_case_safety_wit_45.
Axiom proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Axiom proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Axiom proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Axiom proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Axiom proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Axiom proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Axiom proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6.
Axiom proof_of_check_dict_case_entail_wit_7 : check_dict_case_entail_wit_7.
Axiom proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Axiom proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Axiom proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Axiom proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Axiom proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5.
Axiom proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6.
Axiom proof_of_check_dict_case_return_wit_7 : check_dict_case_return_wit_7.
Axiom proof_of_check_dict_case_partial_solve_wit_1 : check_dict_case_partial_solve_wit_1.
Axiom proof_of_check_dict_case_partial_solve_wit_2 : check_dict_case_partial_solve_wit_2.
Axiom proof_of_check_dict_case_partial_solve_wit_3 : check_dict_case_partial_solve_wit_3.
Axiom proof_of_check_dict_case_partial_solve_wit_4 : check_dict_case_partial_solve_wit_4.
Axiom proof_of_check_dict_case_partial_solve_wit_5 : check_dict_case_partial_solve_wit_5.
Axiom proof_of_check_dict_case_partial_solve_wit_6 : check_dict_case_partial_solve_wit_6.
Axiom proof_of_check_dict_case_partial_solve_wit_7 : check_dict_case_partial_solve_wit_7.
Axiom proof_of_check_dict_case_partial_solve_wit_8 : check_dict_case_partial_solve_wit_8.
Axiom proof_of_check_dict_case_partial_solve_wit_9 : check_dict_case_partial_solve_wit_9.
Axiom proof_of_check_dict_case_partial_solve_wit_10 : check_dict_case_partial_solve_wit_10.
Axiom proof_of_check_dict_case_partial_solve_wit_11 : check_dict_case_partial_solve_wit_11.
Axiom proof_of_check_dict_case_partial_solve_wit_12 : check_dict_case_partial_solve_wit_12.
Axiom proof_of_check_dict_case_partial_solve_wit_13 : check_dict_case_partial_solve_wit_13.

End VC_Correct.
