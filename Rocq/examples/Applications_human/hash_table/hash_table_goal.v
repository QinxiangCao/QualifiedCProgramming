From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program_spec.
Import hash_table_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
Local Open Scope sac_scope.

(*----- Function entails_emp_unfold -----*)

Definition entails_emp_unfold_return_wit_1 :=
(
forall (A: Assertion)  (PreH1 : (entails_emp A )),
  (A )
|--
  TT && emp 
) \/
(
forall (A: Assertion)  (PreH1 : (entails_emp A )),
  (A )
|--
  TT && emp 
).

Definition entails_emp_unfold_return_wit_1_split_goal_spatial :=
forall (A: Assertion)  (PreH1 : (entails_emp A )),
  (A )
|--
  TT && emp 
.

(*----- Function ht_specs_get_hash_spec -----*)

Definition ht_specs_get_hash_spec_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  TT && emp 
&&
(func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F)))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  TT && emp 
&&
(func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F)))
).

(*----- Function ht_specs_get_equal_spec -----*)

Definition ht_specs_get_equal_spec_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  TT && emp 
&&
(func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F)))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  TT && emp 
&&
(func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F)))
).

(*----- Function ht_specs_get_key_free_spec -----*)

Definition ht_specs_get_key_free_spec_return_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  (“ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k : K), (entails_emp (storeK (x) (k)) ) ”
  &&  emp)
  ||
((  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  emp
&&
(func_ptr_spec key_free (fun F =>
ALL (k: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))))
.

(*----- Function ht_specs_get_value_free_spec -----*)

Definition ht_specs_get_value_free_spec_return_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (key_eq: (K -> (K -> Prop))) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
(  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  (“ (value_free = 0) ”
  &&  “ forall (x : Z), forall (v : V), (entails_emp (storeV (x) (v)) ) ”
  &&  emp)
  ||
((  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  emp
&&
(func_ptr_spec value_free (fun F =>
ALL (v: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))))
.

(*----- Function ht_store_map_unfold -----*)

Definition ht_store_map_unfold_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (h: Z) ,
  ((@ht_store_map K V) storeK storeV key_eq h m )
|--
  EX (key_hash: (K -> Z))  (hash: Z)  (equal: Z)  (key_free: Z)  (value_free: Z)  (cap: Z)  (bucks: Z)  (ptrs: (@list Z))  (buckets: (@list (@list (K * V)))) ,
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (h: Z) ,
  ((@ht_store_map K V) storeK storeV key_eq h m )
|--
  EX (key_hash: (K -> Z))  (hash: Z)  (equal: Z)  (key_free: Z)  (value_free: Z)  (bucks: Z)  (ptrs: (@list Z))  (buckets: (@list (@list (K * V)))) ,
(  “ (0 < ((@Zlength Z) (ptrs))) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = ((@Zlength Z) (ptrs))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash ((@Zlength Z) (ptrs)) buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> ((@Zlength Z) (ptrs)))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks ((@Zlength Z) (ptrs)) ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
).

(*----- Function ht_bucket_chains_split_Znth -----*)

Definition ht_bucket_chains_split_Znth_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (idx: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= idx)) (PreH2 : (idx < ((@Zlength Z) (ptrs)))) (PreH3 : (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets)))),
  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
|--
  ((@ht_bucket_chains_except K V) storeK storeV idx ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth idx ptrs 0) (Znth idx buckets inhabitant) )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (idx: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= idx)) (PreH2 : (idx < ((@Zlength Z) (ptrs)))) (PreH3 : (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets)))),
  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
|--
  ((@ht_bucket_chains_except K V) storeK storeV idx ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth idx ptrs 0) (Znth idx buckets inhabitant) )
).

Definition ht_bucket_chains_split_Znth_return_wit_1_split_goal_spatial :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (idx: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= idx)) (PreH2 : (idx < ((@Zlength Z) (ptrs)))) (PreH3 : (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets)))),
  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
|--
  ((@ht_bucket_chains_except K V) storeK storeV idx ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth idx ptrs 0) (Znth idx buckets inhabitant) )
.

(*----- Function ht_chain_nonnull_unfold -----*)

Definition ht_chain_nonnull_unfold_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (bucket: (@list (K * V))) (node: Z)  (PreH1 : (node <> 0)),
  ((@ht_chain K V) storeK storeV node bucket )
|--
  EX (cur_key: Z)  (cur_val: Z)  (cur_next: Z)  (cur_k: K)  (cur_v: V)  (rest_tail: (@list (K * V))) ,
  “ (bucket = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (bucket: (@list (K * V))) (node: Z)  (PreH1 : (node <> 0)),
  ((@ht_chain K V) storeK storeV node bucket )
|--
  EX (cur_key: Z)  (cur_val: Z)  (cur_next: Z)  (cur_k: K)  (cur_v: V)  (rest_tail: (@list (K * V))) ,
  “ (bucket = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
).

(*----- Function ht_ptr_equal -----*)

Definition ht_ptr_equal_safety_wit_1 :=
forall (lhs: Z) (rhs: Z)  (PreH1 : (lhs = rhs)),
  ((( &( "lhs" ) )) # Ptr  |-> lhs)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_ptr_equal_safety_wit_2 :=
forall (lhs: Z) (rhs: Z)  (PreH1 : (lhs <> rhs)),
  ((( &( "lhs" ) )) # Ptr  |-> lhs)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_ptr_equal_return_wit_1 :=
forall (lhs: Z) (rhs: Z)  (PreH1 : (lhs <> rhs)),
  TT && emp 
|--
  “ (lhs <> rhs) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition ht_ptr_equal_return_wit_2 :=
forall (lhs: Z) (rhs: Z)  (PreH1 : (lhs = rhs)),
  TT && emp 
|--
  “ (lhs = rhs) ”
  &&  “ (1 = 1) ”
  &&  emp
.

(*----- Function ht_int_hash -----*)

Definition ht_int_hash_safety_wit_1 :=
forall (key: Z)  (PreH1 : (key <= INT64_MAX)) (PreH2 : (key >= INT64_MIN)),
  ((( &( "key" ) )) # Ptr  |-> key)
|--
  “ (32 <= 63) ”
  &&  “ (0 <= 32) ”
.

Definition ht_int_hash_safety_wit_2 :=
forall (key: Z)  (PreH1 : (key <= INT64_MAX)) (PreH2 : (key >= INT64_MIN)),
  ((( &( "key" ) )) # Ptr  |-> key)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition ht_int_hash_return_wit_1 :=
(
forall (key: Z)  (PreH1 : (key <= INT64_MAX)) (PreH2 : (key >= INT64_MIN)),
  TT && emp 
|--
  “ ((Z.lxor (unsigned_last_nbits (key) (32)) (unsigned_last_nbits ((Z.shiftr (unsigned_last_nbits (key) (64)) 32)) (32))) = (Z.lxor (unsigned_last_nbits (key) (32)) (Z.shiftr (unsigned_last_nbits (key) (64)) 32))) ”
  &&  emp
) \/
(
forall (key: Z)  (PreH1 : (key <= INT64_MAX)) (PreH2 : (key >= INT64_MIN)),
  TT && emp 
|--
  “ ((Z.lxor (unsigned_last_nbits (key) (32)) (unsigned_last_nbits ((Z.shiftr (unsigned_last_nbits (key) (64)) 32)) (32))) = (Z.lxor (unsigned_last_nbits (key) (32)) (Z.shiftr (unsigned_last_nbits (key) (64)) 32))) ”
  &&  emp
).

Definition ht_int_hash_return_wit_1_split_goal_1 :=
forall (key: Z)  (PreH1 : (key <= INT64_MAX)) (PreH2 : (key >= INT64_MIN)),
  ((Z.lxor (unsigned_last_nbits (key) (32)) (unsigned_last_nbits ((Z.shiftr (unsigned_last_nbits (key) (64)) 32)) (32))) = (Z.lxor (unsigned_last_nbits (key) (32)) (Z.shiftr (unsigned_last_nbits (key) (64)) 32)))
.

(*----- Function ht_init -----*)

Definition ht_init_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (key_hash: (K -> Z)) (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 < capacity)) (PreH3 : ((@key_eq_equiv K) key_eq )) (PreH4 : ((@key_eq_hash_compatible K) key_eq key_hash )),
(  (PtrArray.full retval capacity (zeros (capacity)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> retval)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> capacity)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))
|--
  ((@ht_store_map K V) storeK storeV key_eq h (@empty_mapping K V) )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (key_hash: (K -> Z)) (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (capacity <= UINT_MAX)) (PreH2 : (capacity >= 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 < capacity)) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : ((@key_eq_hash_compatible K) key_eq key_hash )),
(  (PtrArray.full retval capacity (zeros (capacity)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> retval)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> capacity)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))
|--
  ((@ht_store_map K V) storeK storeV key_eq h (@empty_mapping K V) )
).

Definition ht_init_return_wit_1_split_goal_spatial :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (key_hash: (K -> Z)) (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (capacity <= UINT_MAX)) (PreH2 : (capacity >= 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 < capacity)) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : ((@key_eq_hash_compatible K) key_eq key_hash )),
(  (PtrArray.full retval capacity (zeros (capacity)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> retval)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> capacity)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))
|--
  ((@ht_store_map K V) storeK storeV key_eq h (@empty_mapping K V) )
.

Definition ht_init_partial_solve_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (key_hash: (K -> Z)) (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z)  (PreH1 : (0 < capacity)) (PreH2 : ((@key_eq_equiv K) key_eq )) (PreH3 : ((@key_eq_hash_compatible K) key_eq key_hash )),
(  (StructPaddinghashtbl h )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |->_)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> capacity)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))
|--
(  “ (0 < capacity) ”
  &&  “ (0 < capacity) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |->_)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> capacity)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))
.

(*----- Function ht_add -----*)

Definition ht_add_safety_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |->_)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (cap <> 0) ”
.

Definition ht_add_safety_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (index = ((key_hash (k)) % ( cap ) ))) (PreH2 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH3 : ((@key_eq_equiv K) key_eq )) (PreH4 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH5 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH6 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH7 : (retval = (key_hash (k)))) (PreH8 : (0 <= (key_hash (k)))) (PreH9 : ((key_hash (k)) <= UINT_MAX)) (PreH10 : (0 < cap)) (PreH11 : (((@Zlength Z) (ptrs)) = cap)) (PreH12 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH15 : ((@buckets_abs K V) key_eq buckets m )) (PreH16 : ((@buckets_hash K V) key_hash cap buckets )) (PreH17 : ((@buckets_unique K V) key_eq buckets )),
(  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_add_safety_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_add_safety_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_key <> key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq cur_k k )) (PreH5 : (retval_2 = 1)) (PreH6 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (index = ((key_hash (k)) % ( cap ) ))) (PreH9 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH12 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH13 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH14 : (retval = (key_hash (k)))) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : ((key_hash (k)) <= UINT_MAX)) (PreH17 : (0 < cap)) (PreH18 : (((@Zlength Z) (ptrs)) = cap)) (PreH19 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH22 : ((@buckets_abs K V) key_eq buckets m )) (PreH23 : ((@buckets_hash K V) key_hash cap buckets )) (PreH24 : ((@buckets_unique K V) key_eq buckets )) (PreH25 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_key <> key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq cur_k k )) (PreH5 : (retval_2 = 1)) (PreH6 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (index = ((key_hash (k)) % ( cap ) ))) (PreH9 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH12 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH13 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH14 : (retval = (key_hash (k)))) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : ((key_hash (k)) <= UINT_MAX)) (PreH17 : (0 < cap)) (PreH18 : (((@Zlength Z) (ptrs)) = cap)) (PreH19 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH22 : ((@buckets_abs K V) key_eq buckets m )) (PreH23 : ((@buckets_hash K V) key_hash cap buckets )) (PreH24 : ((@buckets_unique K V) key_eq buckets )) (PreH25 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq cur_k k )) (PreH6 : (retval_2 = 1)) (PreH7 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH11 : ((@key_eq_equiv K) key_eq )) (PreH12 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH13 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH14 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH15 : (retval = (key_hash (k)))) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : ((key_hash (k)) <= UINT_MAX)) (PreH18 : (0 < cap)) (PreH19 : (((@Zlength Z) (ptrs)) = cap)) (PreH20 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH23 : ((@buckets_abs K V) key_eq buckets m )) (PreH24 : ((@buckets_hash K V) key_hash cap buckets )) (PreH25 : ((@buckets_unique K V) key_eq buckets )) (PreH26 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_8 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq cur_k k )) (PreH6 : (retval_2 = 1)) (PreH7 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH11 : ((@key_eq_equiv K) key_eq )) (PreH12 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH13 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH14 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH15 : (retval = (key_hash (k)))) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : ((key_hash (k)) <= UINT_MAX)) (PreH18 : (0 < cap)) (PreH19 : (((@Zlength Z) (ptrs)) = cap)) (PreH20 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH23 : ((@buckets_abs K V) key_eq buckets m )) (PreH24 : ((@buckets_hash K V) key_hash cap buckets )) (PreH25 : ((@buckets_unique K V) key_eq buckets )) (PreH26 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_add_safety_wit_9 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (key_free = 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_10 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (key_free = 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_11 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (cur_key = key)) (PreH5 : (key_free <> 0)) (PreH6 : ((@store_exclusive K) storeK )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_12 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (cur_key = key)) (PreH5 : (key_free <> 0)) (PreH6 : ((@store_exclusive K) storeK )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_13 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (cur_key = key)) (PreH5 : (key_free = 0)) (PreH6 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_14 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (cur_key = key)) (PreH5 : (key_free = 0)) (PreH6 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_15 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (key_free <> 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_16 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val <> val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (key_free <> 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_add_safety_wit_17 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free = 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_18 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (key_free = 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_add_safety_wit_19 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_20 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (cur_key = key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_21 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_22 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (cur_key = key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_add_safety_wit_23 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free <> 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  “ False ”
.

Definition ht_add_safety_wit_24 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (key_free <> 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # Ptr  |-> val)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  “ False ”
.

Definition ht_add_entail_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |-> (retval % ( cap ) ))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((( &( "index" ) )) # UInt  |-> ((key_hash (k)) % ( cap ) ))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  TT && emp 
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ ((retval % ( cap ) ) < cap) ”
  &&  “ (0 <= (retval % ( cap ) )) ”
  &&  emp
).

Definition ht_add_entail_wit_1_split_goal_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
  ((retval % ( cap ) ) < cap)
.

Definition ht_add_entail_wit_1_split_goal_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
  (0 <= (retval % ( cap ) ))
.

Definition ht_add_entail_wit_2 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  (PtrArray.full bucks cap ptrs )
  **  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (l1: (@list (K * V)))  (l2: (@list (K * V))) ,
(  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) l1 )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  TT && emp 
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) (@nil (K * V)) ) -> ~((key_eq pk k ))) ”
  &&  “ (((@app (K * V)) ((@nil (K * V))) ((Znth (retval % ( cap ) ) buckets inhabitant))) = (Znth (retval % ( cap ) ) buckets inhabitant)) ”
  &&  emp
).

Definition ht_add_entail_wit_2_split_goal_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
  forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) (@nil (K * V)) ) -> ~((key_eq pk k )))
.

Definition ht_add_entail_wit_2_split_goal_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
  (((@app (K * V)) ((@nil (K * V))) ((Znth (retval % ( cap ) ) buckets inhabitant))) = (Znth (retval % ( cap ) ) buckets inhabitant))
.

Definition ht_add_entail_wit_3_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ ~((key_eq cur_k k )) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_entail_wit_3_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ ~((key_eq cur_k k )) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_entail_wit_4_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_entail_wit_4_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_entail_wit_5 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (l1_2: (@list (K * V)))  (l2_2: (@list (K * V))) ,
(  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1_2) (l2_2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1_2 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) cur_next l1_2 )
  **  ((@ht_chain K V) storeK storeV cur_next l2_2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (l1_2: (@list (K * V)))  (l2_2: (@list (K * V))) ,
(  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1_2) (l2_2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1_2 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) cur_next l1_2 )
  **  ((@ht_chain K V) storeK storeV cur_next l2_2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  (storeK key k )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
).

Definition ht_add_return_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free = 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free <> 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free <> 0)) (PreH6 : ((@store_exclusive V) storeV )) (PreH7 : (key_free = 0)) (PreH8 : (cur_key <> key)) (PreH9 : (key_free = 0)) (PreH10 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH11 : (key_eq cur_k k )) (PreH12 : (retval_2 = 1)) (PreH13 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH14 : (node <> 0)) (PreH15 : (index = ((key_hash (k)) % ( cap ) ))) (PreH16 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH19 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH20 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH21 : (retval = (key_hash (k)))) (PreH22 : (0 <= (key_hash (k)))) (PreH23 : ((key_hash (k)) <= UINT_MAX)) (PreH24 : (0 < cap)) (PreH25 : (((@Zlength Z) (ptrs)) = cap)) (PreH26 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH27 : ((@key_eq_equiv K) key_eq )) (PreH28 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH29 : ((@buckets_abs K V) key_eq buckets m )) (PreH30 : ((@buckets_hash K V) key_hash cap buckets )) (PreH31 : ((@buckets_unique K V) key_eq buckets )) (PreH32 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_2 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free <> 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free <> 0)) (PreH6 : ((@store_exclusive V) storeV )) (PreH7 : (cur_key = key)) (PreH8 : (key_free <> 0)) (PreH9 : ((@store_exclusive K) storeK )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_3 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free <> 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free <> 0)) (PreH6 : ((@store_exclusive V) storeV )) (PreH7 : (cur_key = key)) (PreH8 : (key_free = 0)) (PreH9 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_4 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free <> 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free <> 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free <> 0)) (PreH6 : ((@store_exclusive V) storeV )) (PreH7 : (key_free <> 0)) (PreH8 : (cur_key <> key)) (PreH9 : (key_free <> 0)) (PreH10 : ((@store_exclusive K) storeK )) (PreH11 : (key_eq cur_k k )) (PreH12 : (retval_2 = 1)) (PreH13 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH14 : (node <> 0)) (PreH15 : (index = ((key_hash (k)) % ( cap ) ))) (PreH16 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH19 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH20 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH21 : (retval = (key_hash (k)))) (PreH22 : (0 <= (key_hash (k)))) (PreH23 : ((key_hash (k)) <= UINT_MAX)) (PreH24 : (0 < cap)) (PreH25 : (((@Zlength Z) (ptrs)) = cap)) (PreH26 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH27 : ((@key_eq_equiv K) key_eq )) (PreH28 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH29 : ((@buckets_abs K V) key_eq buckets m )) (PreH30 : ((@buckets_hash K V) key_hash cap buckets )) (PreH31 : ((@buckets_unique K V) key_eq buckets )) (PreH32 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_5 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (key_free <> 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free = 0)) (PreH5 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH6 : (key_free <> 0)) (PreH7 : (cur_key <> key)) (PreH8 : (key_free <> 0)) (PreH9 : ((@store_exclusive K) storeK )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_6 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (key_free <> 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free <> 0)) (PreH5 : ((@store_exclusive V) storeV )) (PreH6 : (key_free <> 0)) (PreH7 : (cur_key <> key)) (PreH8 : (key_free <> 0)) (PreH9 : ((@store_exclusive K) storeK )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_7 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (cur_key = key)) (PreH5 : (key_free = 0)) (PreH6 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free = 0)) (PreH5 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH6 : (cur_key = key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_8 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (cur_key = key)) (PreH5 : (key_free = 0)) (PreH6 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free <> 0)) (PreH5 : ((@store_exclusive V) storeV )) (PreH6 : (cur_key = key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_9 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (cur_key = key)) (PreH5 : (key_free <> 0)) (PreH6 : ((@store_exclusive K) storeK )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free = 0)) (PreH5 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH6 : (cur_key = key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_10 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (cur_key = key)) (PreH5 : (key_free <> 0)) (PreH6 : ((@store_exclusive K) storeK )) (PreH7 : (key_eq cur_k k )) (PreH8 : (retval_2 = 1)) (PreH9 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH10 : (node <> 0)) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH15 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH16 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH17 : (retval = (key_hash (k)))) (PreH18 : (0 <= (key_hash (k)))) (PreH19 : ((key_hash (k)) <= UINT_MAX)) (PreH20 : (0 < cap)) (PreH21 : (((@Zlength Z) (ptrs)) = cap)) (PreH22 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH23 : ((@key_eq_equiv K) key_eq )) (PreH24 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH25 : ((@buckets_abs K V) key_eq buckets m )) (PreH26 : ((@buckets_hash K V) key_hash cap buckets )) (PreH27 : ((@buckets_unique K V) key_eq buckets )) (PreH28 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free <> 0)) (PreH5 : ((@store_exclusive V) storeV )) (PreH6 : (cur_key = key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_11 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free = 0)) (PreH3 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH4 : (key_free = 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free = 0)) (PreH5 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH6 : (key_free = 0)) (PreH7 : (cur_key <> key)) (PreH8 : (key_free = 0)) (PreH9 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_12 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_val = val)) (PreH2 : (value_free <> 0)) (PreH3 : ((@store_exclusive V) storeV )) (PreH4 : (key_free = 0)) (PreH5 : (cur_key <> key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (cur_val = val)) (PreH4 : (value_free <> 0)) (PreH5 : ((@store_exclusive V) storeV )) (PreH6 : (key_free = 0)) (PreH7 : (cur_key <> key)) (PreH8 : (key_free = 0)) (PreH9 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_13 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (key_free <> 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free = 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free = 0)) (PreH6 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH7 : (key_free <> 0)) (PreH8 : (cur_key <> key)) (PreH9 : (key_free <> 0)) (PreH10 : ((@store_exclusive K) storeK )) (PreH11 : (key_eq cur_k k )) (PreH12 : (retval_2 = 1)) (PreH13 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH14 : (node <> 0)) (PreH15 : (index = ((key_hash (k)) % ( cap ) ))) (PreH16 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH19 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH20 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH21 : (retval = (key_hash (k)))) (PreH22 : (0 <= (key_hash (k)))) (PreH23 : ((key_hash (k)) <= UINT_MAX)) (PreH24 : (0 < cap)) (PreH25 : (((@Zlength Z) (ptrs)) = cap)) (PreH26 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH27 : ((@key_eq_equiv K) key_eq )) (PreH28 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH29 : ((@buckets_abs K V) key_eq buckets m )) (PreH30 : ((@buckets_hash K V) key_hash cap buckets )) (PreH31 : ((@buckets_unique K V) key_eq buckets )) (PreH32 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_14 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (cur_key = key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free = 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free = 0)) (PreH6 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH7 : (cur_key = key)) (PreH8 : (key_free = 0)) (PreH9 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_15 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (cur_key = key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free = 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free = 0)) (PreH6 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH7 : (cur_key = key)) (PreH8 : (key_free <> 0)) (PreH9 : ((@store_exclusive K) storeK )) (PreH10 : (key_eq cur_k k )) (PreH11 : (retval_2 = 1)) (PreH12 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH13 : (node <> 0)) (PreH14 : (index = ((key_hash (k)) % ( cap ) ))) (PreH15 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH16 : ((@key_eq_equiv K) key_eq )) (PreH17 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH18 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH19 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH20 : (retval = (key_hash (k)))) (PreH21 : (0 <= (key_hash (k)))) (PreH22 : ((key_hash (k)) <= UINT_MAX)) (PreH23 : (0 < cap)) (PreH24 : (((@Zlength Z) (ptrs)) = cap)) (PreH25 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH26 : ((@key_eq_equiv K) key_eq )) (PreH27 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH28 : ((@buckets_abs K V) key_eq buckets m )) (PreH29 : ((@buckets_hash K V) key_hash cap buckets )) (PreH30 : ((@buckets_unique K V) key_eq buckets )) (PreH31 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_16 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free = 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free = 0)) (PreH4 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH5 : (key_free = 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (value_free = 0)) (PreH4 : (cur_val <> val)) (PreH5 : (value_free = 0)) (PreH6 : forall (x : Z), forall (v_2 : V), (entails_emp (storeV (x) (v_2)) )) (PreH7 : (key_free = 0)) (PreH8 : (cur_key <> key)) (PreH9 : (key_free = 0)) (PreH10 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH11 : (key_eq cur_k k )) (PreH12 : (retval_2 = 1)) (PreH13 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH14 : (node <> 0)) (PreH15 : (index = ((key_hash (k)) % ( cap ) ))) (PreH16 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH19 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH20 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH21 : (retval = (key_hash (k)))) (PreH22 : (0 <= (key_hash (k)))) (PreH23 : ((key_hash (k)) <= UINT_MAX)) (PreH24 : (0 < cap)) (PreH25 : (((@Zlength Z) (ptrs)) = cap)) (PreH26 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH27 : ((@key_eq_equiv K) key_eq )) (PreH28 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH29 : ((@buckets_abs K V) key_eq buckets m )) (PreH30 : ((@buckets_hash K V) key_hash cap buckets )) (PreH31 : ((@buckets_unique K V) key_eq buckets )) (PreH32 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_return_wit_17 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (retval_2 <> 0)) (PreH2 : (node = 0)) (PreH3 : (index = ((key_hash (k)) % ( cap ) ))) (PreH4 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH7 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH8 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH9 : (retval = (key_hash (k)))) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : ((key_hash (k)) <= UINT_MAX)) (PreH12 : (0 < cap)) (PreH13 : (((@Zlength Z) (ptrs)) = cap)) (PreH14 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH17 : ((@buckets_abs K V) key_eq buckets m )) (PreH18 : ((@buckets_hash K V) key_hash cap buckets )) (PreH19 : ((@buckets_unique K V) key_eq buckets )),
(  (PtrArray.full bucks cap ((@replace_Znth Z) (index) (retval_2) (ptrs)) )
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> (Znth index ptrs 0))
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cap <= UINT_MAX)) (PreH2 : (cap >= 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (node = 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )),
(  (PtrArray.full bucks cap ((@replace_Znth Z) (index) (retval_2) (ptrs)) )
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> (Znth index ptrs 0))
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )
).

Definition ht_add_partial_solve_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) ,
  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  (storeV val v )
|--
  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  (storeV val v )
.

Definition ht_add_partial_solve_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  (storeV val v )
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) ))) (PreH2 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH3 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH4 : (retval = (key_hash (k)))) (PreH5 : (0 <= (key_hash (k)))) (PreH6 : ((key_hash (k)) <= UINT_MAX)) (PreH7 : (0 < cap)) (PreH8 : (((@Zlength Z) (ptrs)) = cap)) (PreH9 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < ((@Zlength Z) (ptrs))) ”
  &&  “ (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (((bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR)))) # Ptr  |-> (Znth ((key_hash (k)) % ( cap ) ) ptrs 0))
  **  (PtrArray.missing_i bucks ((key_hash (k)) % ( cap ) ) 0 cap ptrs )
  **  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node <> 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_partial_solve_wit_8 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node <> 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (node <> 0) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_partial_solve_wit_9 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V)))  `(Inhabited (@list (K * V))) (PreH1 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH2 : (node <> 0)) (PreH3 : (index = ((key_hash (k)) % ( cap ) ))) (PreH4 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH7 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH8 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH9 : (retval = (key_hash (k)))) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : ((key_hash (k)) <= UINT_MAX)) (PreH12 : (0 < cap)) (PreH13 : (((@Zlength Z) (ptrs)) = cap)) (PreH14 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH17 : ((@buckets_abs K V) key_eq buckets m )) (PreH18 : ((@buckets_hash K V) key_hash cap buckets )) (PreH19 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_add_partial_solve_wit_10 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_11 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq cur_k k )) (PreH6 : (retval_2 = 1)) (PreH7 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH11 : ((@key_eq_equiv K) key_eq )) (PreH12 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH13 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH14 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH15 : (retval = (key_hash (k)))) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : ((key_hash (k)) <= UINT_MAX)) (PreH18 : (0 < cap)) (PreH19 : (((@Zlength Z) (ptrs)) = cap)) (PreH20 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH23 : ((@buckets_abs K V) key_eq buckets m )) (PreH24 : ((@buckets_hash K V) key_hash cap buckets )) (PreH25 : ((@buckets_unique K V) key_eq buckets )) (PreH26 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
(  “ (key_free <> 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_12 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq cur_k k )) (PreH6 : (retval_2 = 1)) (PreH7 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH11 : ((@key_eq_equiv K) key_eq )) (PreH12 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH13 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH14 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH15 : (retval = (key_hash (k)))) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : ((key_hash (k)) <= UINT_MAX)) (PreH18 : (0 < cap)) (PreH19 : (((@Zlength Z) (ptrs)) = cap)) (PreH20 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH23 : ((@buckets_abs K V) key_eq buckets m )) (PreH24 : ((@buckets_hash K V) key_hash cap buckets )) (PreH25 : ((@buckets_unique K V) key_eq buckets )) (PreH26 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
(  “ (key_free <> 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
.

Definition ht_add_partial_solve_wit_13 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_key = key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq cur_k k )) (PreH5 : (retval_2 = 1)) (PreH6 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (index = ((key_hash (k)) % ( cap ) ))) (PreH9 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH12 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH13 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH14 : (retval = (key_hash (k)))) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : ((key_hash (k)) <= UINT_MAX)) (PreH17 : (0 < cap)) (PreH18 : (((@Zlength Z) (ptrs)) = cap)) (PreH19 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH22 : ((@buckets_abs K V) key_eq buckets m )) (PreH23 : ((@buckets_hash K V) key_hash cap buckets )) (PreH24 : ((@buckets_unique K V) key_eq buckets )) (PreH25 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (cur_key = key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_14 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (cur_key = key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq cur_k k )) (PreH5 : (retval_2 = 1)) (PreH6 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (index = ((key_hash (k)) % ( cap ) ))) (PreH9 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH12 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH13 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH14 : (retval = (key_hash (k)))) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : ((key_hash (k)) <= UINT_MAX)) (PreH17 : (0 < cap)) (PreH18 : (((@Zlength Z) (ptrs)) = cap)) (PreH19 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH22 : ((@buckets_abs K V) key_eq buckets m )) (PreH23 : ((@buckets_hash K V) key_hash cap buckets )) (PreH24 : ((@buckets_unique K V) key_eq buckets )) (PreH25 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
(  “ (cur_key = key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
.

Definition ht_add_partial_solve_wit_15 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq cur_k k )) (PreH6 : (retval_2 = 1)) (PreH7 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH11 : ((@key_eq_equiv K) key_eq )) (PreH12 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH13 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH14 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH15 : (retval = (key_hash (k)))) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : ((key_hash (k)) <= UINT_MAX)) (PreH18 : (0 < cap)) (PreH19 : (((@Zlength Z) (ptrs)) = cap)) (PreH20 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH23 : ((@buckets_abs K V) key_eq buckets m )) (PreH24 : ((@buckets_hash K V) key_hash cap buckets )) (PreH25 : ((@buckets_unique K V) key_eq buckets )) (PreH26 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_free = 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_16 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free = 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free = 0)) (PreH8 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
(  “ (value_free <> 0) ”
  &&  “ (cur_val <> val) ”
  &&  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  “ (key_free = 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeV cur_val cur_v )
  **  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_17 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free <> 0)) (PreH7 : ((@store_exclusive K) storeK )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
(  “ (value_free <> 0) ”
  &&  “ (cur_val <> val) ”
  &&  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  “ (cur_key = key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeV cur_val cur_v )
  **  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
.

Definition ht_add_partial_solve_wit_18 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (cur_key = key)) (PreH6 : (key_free = 0)) (PreH7 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH8 : (key_eq cur_k k )) (PreH9 : (retval_2 = 1)) (PreH10 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH11 : (node <> 0)) (PreH12 : (index = ((key_hash (k)) % ( cap ) ))) (PreH13 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH16 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH17 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH18 : (retval = (key_hash (k)))) (PreH19 : (0 <= (key_hash (k)))) (PreH20 : ((key_hash (k)) <= UINT_MAX)) (PreH21 : (0 < cap)) (PreH22 : (((@Zlength Z) (ptrs)) = cap)) (PreH23 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH24 : ((@key_eq_equiv K) key_eq )) (PreH25 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH26 : ((@buckets_abs K V) key_eq buckets m )) (PreH27 : ((@buckets_hash K V) key_hash cap buckets )) (PreH28 : ((@buckets_unique K V) key_eq buckets )) (PreH29 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
|--
(  “ (value_free <> 0) ”
  &&  “ (cur_val <> val) ”
  &&  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  “ (cur_key = key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeV cur_val cur_v )
  **  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))))
.

Definition ht_add_partial_solve_wit_19 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (value_free <> 0)) (PreH2 : (cur_val <> val)) (PreH3 : (value_free <> 0)) (PreH4 : ((@store_exclusive V) storeV )) (PreH5 : (key_free <> 0)) (PreH6 : (cur_key <> key)) (PreH7 : (key_free <> 0)) (PreH8 : ((@store_exclusive K) storeK )) (PreH9 : (key_eq cur_k k )) (PreH10 : (retval_2 = 1)) (PreH11 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH12 : (node <> 0)) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH17 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH18 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH19 : (retval = (key_hash (k)))) (PreH20 : (0 <= (key_hash (k)))) (PreH21 : ((key_hash (k)) <= UINT_MAX)) (PreH22 : (0 < cap)) (PreH23 : (((@Zlength Z) (ptrs)) = cap)) (PreH24 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH25 : ((@key_eq_equiv K) key_eq )) (PreH26 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH27 : ((@buckets_abs K V) key_eq buckets m )) (PreH28 : ((@buckets_hash K V) key_hash cap buckets )) (PreH29 : ((@buckets_unique K V) key_eq buckets )) (PreH30 : (retval_2 <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
|--
(  “ (value_free <> 0) ”
  &&  “ (cur_val <> val) ”
  &&  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  “ (key_free <> 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeV cur_val cur_v )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec value_free (fun F =>
ALL (v_2: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))))
.

Definition ht_add_partial_solve_wit_20 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node = 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (node = 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_21 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (retval_2 <> 0)) (PreH2 : (node = 0)) (PreH3 : (index = ((key_hash (k)) % ( cap ) ))) (PreH4 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH7 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH8 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH9 : (retval = (key_hash (k)))) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : ((key_hash (k)) <= UINT_MAX)) (PreH12 : (0 < cap)) (PreH13 : (((@Zlength Z) (ptrs)) = cap)) (PreH14 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH17 : ((@buckets_abs K V) key_eq buckets m )) (PreH18 : ((@buckets_hash K V) key_hash cap buckets )) (PreH19 : ((@buckets_unique K V) key_eq buckets )),
(  (UndefStructPredht_node retval_2 )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (retval_2 <> 0) ”
  &&  “ (node = 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (((bucks + (index * sizeof(PTR)))) # Ptr  |-> (Znth index ptrs 0))
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  (UndefStructPredht_node retval_2 )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_partial_solve_wit_22 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (retval_2 <> 0)) (PreH2 : (node = 0)) (PreH3 : (index = ((key_hash (k)) % ( cap ) ))) (PreH4 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k )))) (PreH7 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH8 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH9 : (retval = (key_hash (k)))) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : ((key_hash (k)) <= UINT_MAX)) (PreH12 : (0 < cap)) (PreH13 : (((@Zlength Z) (ptrs)) = cap)) (PreH14 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH17 : ((@buckets_abs K V) key_eq buckets m )) (PreH18 : ((@buckets_hash K V) key_hash cap buckets )) (PreH19 : ((@buckets_unique K V) key_eq buckets )),
(  (StructPaddinght_node retval_2 )
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> (Znth index ptrs 0))
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (retval_2 <> 0) ”
  &&  “ (node = 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq pk k ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (((bucks + (index * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> (Znth index ptrs 0))
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (storeV val v )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_add_which_implies_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (v: V) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (v: V) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
).

Definition ht_add_which_implies_wit_1_split_goal_spatial :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (v: V) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
.

(*----- Function ht_find -----*)

Definition ht_find_safety_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (valid <> 0)),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |->_)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (cap <> 0) ”
.

Definition ht_find_safety_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (index = ((key_hash (k)) % ( cap ) ))) (PreH2 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH3 : ((@key_eq_equiv K) key_eq )) (PreH4 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH5 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH6 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH7 : (retval = (key_hash (k)))) (PreH8 : (0 <= (key_hash (k)))) (PreH9 : ((key_hash (k)) <= UINT_MAX)) (PreH10 : (0 < cap)) (PreH11 : (((@Zlength Z) (ptrs)) = cap)) (PreH12 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH15 : ((@buckets_abs K V) key_eq buckets m )) (PreH16 : ((@buckets_hash K V) key_hash cap buckets )) (PreH17 : ((@buckets_unique K V) key_eq buckets )) (PreH18 : (valid <> 0)),
(  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_find_safety_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_find_safety_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_find_safety_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_find_safety_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node = 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )) (PreH19 : (valid <> 0)),
(  ((( &( "index" ) )) # UInt  |-> index)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_find_safety_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node = 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )) (PreH19 : (valid <> 0)),
(  ((( &( "index" ) )) # UInt  |-> index)
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((valid) # Int  |-> 0)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_find_entail_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (valid <> 0)),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |-> (retval % ( cap ) ))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((( &( "index" ) )) # UInt  |-> ((key_hash (k)) % ( cap ) ))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (valid <> 0)),
(  TT && emp 
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ ((retval % ( cap ) ) < cap) ”
  &&  “ (0 <= (retval % ( cap ) )) ”
  &&  emp
).

Definition ht_find_entail_wit_1_split_goal_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (valid <> 0)),
  ((retval % ( cap ) ) < cap)
.

Definition ht_find_entail_wit_1_split_goal_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (valid <> 0)),
  (0 <= (retval % ( cap ) ))
.

Definition ht_find_entail_wit_2 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
(  (PtrArray.full bucks cap ptrs )
  **  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (l1: (@list (K * V)))  (l2: (@list (K * V))) ,
(  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) l1 )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
(  TT && emp 
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) (@nil (K * V)) ) -> ~((key_eq k pk ))) ”
  &&  “ (((@app (K * V)) ((@nil (K * V))) ((Znth (retval % ( cap ) ) buckets inhabitant))) = (Znth (retval % ( cap ) ) buckets inhabitant)) ”
  &&  emp
).

Definition ht_find_entail_wit_2_split_goal_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
  forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) (@nil (K * V)) ) -> ~((key_eq k pk )))
.

Definition ht_find_entail_wit_2_split_goal_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
  (((@app (K * V)) ((@nil (K * V))) ((Znth (retval % ( cap ) ) buckets inhabitant))) = (Znth (retval % ( cap ) ) buckets inhabitant))
.

Definition ht_find_entail_wit_3_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ ~((key_eq cur_k k )) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_entail_wit_3_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ ~((key_eq cur_k k )) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_entail_wit_4_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_entail_wit_4_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_eq cur_k k ) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_entail_wit_5 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (l1_2: (@list (K * V)))  (l2_2: (@list (K * V))) ,
(  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1_2) (l2_2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1_2 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) cur_next l1_2 )
  **  ((@ht_chain K V) storeK storeV cur_next l2_2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : ~((key_eq cur_k k ))) (PreH2 : (retval_2 = 0)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 = 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  EX (l1_2: (@list (K * V)))  (l2_2: (@list (K * V))) ,
(  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1_2) (l2_2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1_2 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) cur_next l1_2 )
  **  ((@ht_chain K V) storeK storeV cur_next l2_2 )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  (storeK key k )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
).

Definition ht_find_return_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node = 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )) (PreH19 : (valid <> 0)),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |-> 0)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV 0 v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV key_eq h m k 0 ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (0 = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_find_return_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval_2: Z)  `(Inhabited (@list (K * V))) (PreH1 : (key_eq cur_k k )) (PreH2 : (retval_2 = 1)) (PreH3 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (index = ((key_hash (k)) % ( cap ) ))) (PreH6 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH9 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH10 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH11 : (retval = (key_hash (k)))) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : ((key_hash (k)) <= UINT_MAX)) (PreH14 : (0 < cap)) (PreH15 : (((@Zlength Z) (ptrs)) = cap)) (PreH16 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH19 : ((@buckets_abs K V) key_eq buckets m )) (PreH20 : ((@buckets_hash K V) key_hash cap buckets )) (PreH21 : ((@buckets_unique K V) key_eq buckets )) (PreH22 : (valid <> 0)) (PreH23 : (retval_2 <> 0)),
(  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |-> 1)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_3 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_3 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_3 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_3 =>
  (“ (retval_3 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV cur_val v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV key_eq h m k cur_val ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (cur_val = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_find_partial_solve_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z)  (PreH1 : (valid <> 0)),
  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)
|--
  “ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)
.

Definition ht_find_partial_solve_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (valid <> 0)),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((valid) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((valid) # Int  |->_)
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_find_partial_solve_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (valid <> 0)),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_find_partial_solve_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  (PreH1 : (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) ))) (PreH2 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH3 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH4 : (retval = (key_hash (k)))) (PreH5 : (0 <= (key_hash (k)))) (PreH6 : ((key_hash (k)) <= UINT_MAX)) (PreH7 : (0 < cap)) (PreH8 : (((@Zlength Z) (ptrs)) = cap)) (PreH9 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (valid <> 0)),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < ((@Zlength Z) (ptrs))) ”
  &&  “ (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_find_partial_solve_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
(  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_find_partial_solve_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )) (PreH14 : (valid <> 0)),
(  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  (((bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR)))) # Ptr  |-> (Znth ((key_hash (k)) % ( cap ) ) ptrs 0))
  **  (PtrArray.missing_i bucks ((key_hash (k)) % ( cap ) ) 0 cap ptrs )
  **  ((@ht_chain_seg K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_find_partial_solve_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node <> 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )) (PreH19 : (valid <> 0)),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_partial_solve_wit_8 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z)  `(Inhabited (@list (K * V))) (PreH1 : (node <> 0)) (PreH2 : (index = ((key_hash (k)) % ( cap ) ))) (PreH3 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH6 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH7 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH8 : (retval = (key_hash (k)))) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : ((key_hash (k)) <= UINT_MAX)) (PreH11 : (0 < cap)) (PreH12 : (((@Zlength Z) (ptrs)) = cap)) (PreH13 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH16 : ((@buckets_abs K V) key_eq buckets m )) (PreH17 : ((@buckets_hash K V) key_hash cap buckets )) (PreH18 : ((@buckets_unique K V) key_eq buckets )) (PreH19 : (valid <> 0)),
(  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  ((@ht_chain K V) storeK storeV node l2 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (node <> 0) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  ((@ht_chain K V) storeK storeV node l2 )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_partial_solve_wit_9 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) (key_hash: (K -> Z)) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (cap: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (retval: Z) (l1: (@list (K * V))) (l2: (@list (K * V))) (index: Z) (node: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V)))  `(Inhabited (@list (K * V))) (PreH1 : (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH2 : (node <> 0)) (PreH3 : (index = ((key_hash (k)) % ( cap ) ))) (PreH4 : (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant))) (PreH5 : ((@key_eq_equiv K) key_eq )) (PreH6 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk )))) (PreH7 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH8 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH9 : (retval = (key_hash (k)))) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : ((key_hash (k)) <= UINT_MAX)) (PreH12 : (0 < cap)) (PreH13 : (((@Zlength Z) (ptrs)) = cap)) (PreH14 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH17 : ((@buckets_abs K V) key_eq buckets m )) (PreH18 : ((@buckets_hash K V) key_hash cap buckets )) (PreH19 : ((@buckets_unique K V) key_eq buckets )) (PreH20 : (valid <> 0)),
(  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (l2 = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((@app (K * V)) (l1) (l2)) = (Znth index buckets inhabitant)) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) l1 ) -> ~((key_eq k pk ))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (valid <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) node l1 )
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  ((valid) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_find_which_implies_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
).

Definition ht_find_which_implies_wit_1_split_goal_spatial :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (buckets: (@list (@list (K * V)))) (ptrs: (@list Z)) (index: Z)  `(Inhabited (@list (K * V))),
  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
|--
  ((@ht_chain_seg K V) storeK storeV (Znth index ptrs 0) (Znth index ptrs 0) (@nil (K * V)) )
  **  ((@ht_chain K V) storeK storeV (Znth index ptrs 0) (Znth index buckets inhabitant) )
.

(*----- Function ht_remove -----*)

Definition ht_remove_safety_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |->_)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (cap <> 0) ”
.

Definition ht_remove_safety_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH5 : ((@buckets_abs K V) key_eq buckets m )) (PreH6 : ((@buckets_hash K V) key_hash cap buckets )) (PreH7 : ((@buckets_unique K V) key_eq buckets )) (PreH8 : (0 <= (key_hash (k)))) (PreH9 : (index = ((key_hash (k)) % ( cap ) ))) (PreH10 : (0 <= index)) (PreH11 : (index < cap)) (PreH12 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH13 : ((@key_eq_equiv K) key_eq )) (PreH14 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_remove_safety_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_eq k cur_k )) (PreH2 : (retval = 1)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval = 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ False ”
.

Definition ht_remove_safety_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : ~((key_eq k cur_k ))) (PreH2 : (retval = 0)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ False ”
.

Definition ht_remove_safety_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key <> key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_remove_safety_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key <> key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_remove_safety_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ False ”
.

Definition ht_remove_safety_wit_8 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ False ”
.

Definition ht_remove_safety_wit_9 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_remove_safety_wit_10 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_remove_safety_wit_11 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_remove_safety_wit_12 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  ((( &( "result" ) )) # Ptr  |-> cur_val)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ht_remove_safety_wit_13 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (node = 0)) (PreH2 : (0 < cap)) (PreH3 : (((@Zlength Z) (ptrs)) = cap)) (PreH4 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : (index = ((key_hash (k)) % ( cap ) ))) (PreH11 : (0 <= index)) (PreH12 : (index < cap)) (PreH13 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_remove_safety_wit_14 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (node = 0)) (PreH2 : (0 < cap)) (PreH3 : (((@Zlength Z) (ptrs)) = cap)) (PreH4 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : (index = ((key_hash (k)) % ( cap ) ))) (PreH11 : (0 <= index)) (PreH12 : (index < cap)) (PreH13 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "index" ) )) # UInt  |-> index)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((( &( "node_ref" ) )) # Ptr  |-> node_ref)
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |-> 0)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_remove_entail_wit_1 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  (storeK key k )
  **  ((( &( "index" ) )) # UInt  |-> (retval % ( cap ) ))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((( &( "index" ) )) # UInt  |-> ((key_hash (k)) % ( cap ) ))
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
(  TT && emp 
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  “ ((retval % ( cap ) ) < cap) ”
  &&  “ (0 <= (retval % ( cap ) )) ”
  &&  emp
).

Definition ht_remove_entail_wit_1_split_goal_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
  ((retval % ( cap ) ) < cap)
.

Definition ht_remove_entail_wit_1_split_goal_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (retval = (key_hash (k)))) (PreH2 : (0 <= (key_hash (k)))) (PreH3 : ((key_hash (k)) <= UINT_MAX)) (PreH4 : (0 < cap)) (PreH5 : (((@Zlength Z) (ptrs)) = cap)) (PreH6 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH7 : ((@key_eq_equiv K) key_eq )) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )),
  (0 <= (retval % ( cap ) ))
.

Definition ht_remove_entail_wit_2 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (pre: (@list (K * V)))  (rest: (@list (K * V)))  (node: Z) ,
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (((@Znth (@list (K * V))) (((key_hash (k)) % ( cap ) )) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks ((key_hash (k)) % ( cap ) ) 0 cap ptrs )
  **  (((bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR)))) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR) ) ) (bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR))) pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  `(Inhabited (@list (K * V))) (PreH1 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH2 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH3 : (retval = (key_hash (k)))) (PreH4 : (0 <= (key_hash (k)))) (PreH5 : ((key_hash (k)) <= UINT_MAX)) (PreH6 : (0 < cap)) (PreH7 : (((@Zlength Z) (ptrs)) = cap)) (PreH8 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH9 : ((@key_eq_equiv K) key_eq )) (PreH10 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH11 : ((@buckets_abs K V) key_eq buckets m )) (PreH12 : ((@buckets_hash K V) key_hash cap buckets )) (PreH13 : ((@buckets_unique K V) key_eq buckets )),
(  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) (Znth ((key_hash (k)) % ( cap ) ) buckets inhabitant) )
  **  (storeK key k )
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (pre: (@list (K * V)))  (rest: (@list (K * V))) ,
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (((@Znth (@list (K * V))) (((key_hash (k)) % ( cap ) )) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  ((@ht_bucket_chains_except K V) storeK storeV ((key_hash (k)) % ( cap ) ) ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR) ) ) (bucks + (((key_hash (k)) % ( cap ) ) * sizeof(PTR))) pre )
  **  ((@ht_chain K V) storeK storeV (Znth ((key_hash (k)) % ( cap ) ) ptrs 0) rest )
  **  (storeK key k )
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
).

Definition ht_remove_entail_wit_3_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_eq k cur_k )) (PreH2 : (retval = 1)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval = 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ ~((key_eq k cur_k )) ”
  &&  “ (retval = 0) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval = 0) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_entail_wit_3_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : ~((key_eq k cur_k ))) (PreH2 : (retval = 0)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval = 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ ~((key_eq k cur_k )) ”
  &&  “ (retval = 0) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval = 0) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_entail_wit_4_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_eq k cur_k )) (PreH2 : (retval = 1)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_entail_wit_4_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : ~((key_eq k cur_k ))) (PreH2 : (retval = 0)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_entail_wit_5 :=
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : ~((key_eq k cur_k ))) (PreH2 : (retval = 0)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval = 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (pre_2: (@list (K * V)))  (rest_2: (@list (K * V)))  (node_2: Z) ,
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre_2) (rest_2))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre_2 ) -> ~((key_eq k pk ))) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> node_2)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) &(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next") pre_2 )
  **  ((@ht_chain K V) storeK storeV node_2 rest_2 )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
) \/
(
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (key: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : ~((key_eq k cur_k ))) (PreH2 : (retval = 0)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval = 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  EX (pre_2: (@list (K * V)))  (rest_2: (@list (K * V))) ,
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre_2) (rest_2))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre_2 ) -> ~((key_eq k pk ))) ”
  &&  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) &(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next") pre_2 )
  **  ((@ht_chain K V) storeK storeV cur_next rest_2 )
  **  (storeK key k )
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
).

Definition ht_remove_return_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (node = 0)) (PreH2 : (0 < cap)) (PreH3 : (((@Zlength Z) (ptrs)) = cap)) (PreH4 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : (index = ((key_hash (k)) % ( cap ) ))) (PreH11 : (0 <= index)) (PreH12 : (index < cap)) (PreH13 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |-> 0)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV 0 v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (0 = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_remove_return_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  (storeK key k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |-> 1)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV cur_val v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (cur_val = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_remove_return_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |-> 1)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV cur_val v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (cur_val = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_remove_return_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |-> 1)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV cur_val v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (cur_val = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_remove_return_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |-> 1)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV cur_val v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  ||
  (“ ((m (k)) = (@None V)) ”
  &&  “ (cur_val = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))
.

Definition ht_remove_partial_solve_wit_1 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) ,
  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
|--
  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
.

Definition ht_remove_partial_solve_wit_2 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_3 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z)  (PreH1 : (0 < cap)) (PreH2 : (((@Zlength Z) (ptrs)) = cap)) (PreH3 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH4 : ((@key_eq_equiv K) key_eq )) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_4 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (retval: Z)  (PreH1 : (((key_hash (k)) % ( cap ) ) = ((key_hash (k)) % ( cap ) ))) (PreH2 : (0 <= ((key_hash (k)) % ( cap ) ))) (PreH3 : (((key_hash (k)) % ( cap ) ) < cap)) (PreH4 : (retval = (key_hash (k)))) (PreH5 : (0 <= (key_hash (k)))) (PreH6 : ((key_hash (k)) <= UINT_MAX)) (PreH7 : (0 < cap)) (PreH8 : (((@Zlength Z) (ptrs)) = cap)) (PreH9 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH10 : ((@key_eq_equiv K) key_eq )) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )),
(  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < ((@Zlength Z) (ptrs))) ”
  &&  “ (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets))) ”
  &&  “ (0 <= ((key_hash (k)) % ( cap ) )) ”
  &&  “ (((key_hash (k)) % ( cap ) ) < cap) ”
  &&  “ (retval = (key_hash (k))) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ ((key_hash (k)) <= UINT_MAX) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )
  **  (storeK key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.full bucks cap ptrs )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec hash (fun F =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval_2 =>
  (“ (retval_2 = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_5 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (node <> 0)) (PreH2 : (0 < cap)) (PreH3 : (((@Zlength Z) (ptrs)) = cap)) (PreH4 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : (index = ((key_hash (k)) % ( cap ) ))) (PreH11 : (0 <= index)) (PreH12 : (index < cap)) (PreH13 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))
|--
(  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_6 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z)  (PreH1 : (node <> 0)) (PreH2 : (0 < cap)) (PreH3 : (((@Zlength Z) (ptrs)) = cap)) (PreH4 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH5 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH6 : ((@buckets_abs K V) key_eq buckets m )) (PreH7 : ((@buckets_hash K V) key_hash cap buckets )) (PreH8 : ((@buckets_unique K V) key_eq buckets )) (PreH9 : (0 <= (key_hash (k)))) (PreH10 : (index = ((key_hash (k)) % ( cap ) ))) (PreH11 : (0 <= index)) (PreH12 : (index < cap)) (PreH13 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH14 : ((@key_eq_equiv K) key_eq )) (PreH15 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((@ht_chain K V) storeK storeV node rest )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (node <> 0) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  ((@ht_chain K V) storeK storeV node rest )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_7 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V)))  (PreH1 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH2 : (node <> 0)) (PreH3 : (0 < cap)) (PreH4 : (((@Zlength Z) (ptrs)) = cap)) (PreH5 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH6 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH7 : ((@buckets_abs K V) key_eq buckets m )) (PreH8 : ((@buckets_hash K V) key_hash cap buckets )) (PreH9 : ((@buckets_unique K V) key_eq buckets )) (PreH10 : (0 <= (key_hash (k)))) (PreH11 : (index = ((key_hash (k)) % ( cap ) ))) (PreH12 : (0 <= index)) (PreH13 : (index < cap)) (PreH14 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH15 : ((@key_eq_equiv K) key_eq )) (PreH16 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))),
(  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  (storeK key k )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> node)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_8 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_eq k cur_k )) (PreH2 : (retval = 1)) (PreH3 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH4 : (node <> 0)) (PreH5 : (0 < cap)) (PreH6 : (((@Zlength Z) (ptrs)) = cap)) (PreH7 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH8 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH9 : ((@buckets_abs K V) key_eq buckets m )) (PreH10 : ((@buckets_hash K V) key_hash cap buckets )) (PreH11 : ((@buckets_unique K V) key_eq buckets )) (PreH12 : (0 <= (key_hash (k)))) (PreH13 : (index = ((key_hash (k)) % ( cap ) ))) (PreH14 : (0 <= index)) (PreH15 : (index < cap)) (PreH16 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH17 : ((@key_eq_equiv K) key_eq )) (PreH18 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH19 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
(((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_remove_partial_solve_wit_9 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_free <> 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  (storeK cur_key cur_k )
  **  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_remove_partial_solve_wit_10 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free <> 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free <> 0)) (PreH4 : ((@store_exclusive K) storeK )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  (storeK key k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (key_free <> 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK key k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_remove_partial_solve_wit_11 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free = 0)) (PreH3 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (cur_key = key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_partial_solve_wit_12 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (cur_key = key)) (PreH2 : (key_free <> 0)) (PreH3 : ((@store_exclusive K) storeK )) (PreH4 : (key_eq k cur_k )) (PreH5 : (retval = 1)) (PreH6 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH7 : (node <> 0)) (PreH8 : (0 < cap)) (PreH9 : (((@Zlength Z) (ptrs)) = cap)) (PreH10 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH11 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH12 : ((@buckets_abs K V) key_eq buckets m )) (PreH13 : ((@buckets_hash K V) key_hash cap buckets )) (PreH14 : ((@buckets_unique K V) key_eq buckets )) (PreH15 : (0 <= (key_hash (k)))) (PreH16 : (index = ((key_hash (k)) % ( cap ) ))) (PreH17 : (0 <= index)) (PreH18 : (index < cap)) (PreH19 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH20 : ((@key_eq_equiv K) key_eq )) (PreH21 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH22 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
|--
(  “ (cur_key = key) ”
  &&  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec key_free (fun F =>
ALL (k_2: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k_2 )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F))
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
.

Definition ht_remove_partial_solve_wit_13 :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_eq: (K -> (K -> Prop))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) (key_hash: (K -> Z)) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) (bucks: Z) (ptrs: (@list Z)) (buckets: (@list (@list (K * V)))) (cap: Z) (pre: (@list (K * V))) (rest: (@list (K * V))) (node: Z) (index: Z) (node_ref: Z) (cur_key: Z) (cur_val: Z) (cur_next: Z) (cur_k: K) (cur_v: V) (rest_tail: (@list (K * V))) (retval: Z)  (PreH1 : (key_free = 0)) (PreH2 : (cur_key <> key)) (PreH3 : (key_free = 0)) (PreH4 : forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) )) (PreH5 : (key_eq k cur_k )) (PreH6 : (retval = 1)) (PreH7 : (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail)))) (PreH8 : (node <> 0)) (PreH9 : (0 < cap)) (PreH10 : (((@Zlength Z) (ptrs)) = cap)) (PreH11 : (((@Zlength (@list (K * V))) (buckets)) = cap)) (PreH12 : ((@key_eq_hash_compatible K) key_eq key_hash )) (PreH13 : ((@buckets_abs K V) key_eq buckets m )) (PreH14 : ((@buckets_hash K V) key_hash cap buckets )) (PreH15 : ((@buckets_unique K V) key_eq buckets )) (PreH16 : (0 <= (key_hash (k)))) (PreH17 : (index = ((key_hash (k)) % ( cap ) ))) (PreH18 : (0 <= index)) (PreH19 : (index < cap)) (PreH20 : (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest)))) (PreH21 : ((@key_eq_equiv K) key_eq )) (PreH22 : forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk )))) (PreH23 : (retval <> 0)),
(  (storeK key k )
  **  (storeK cur_key cur_k )
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
|--
(  “ (key_free = 0) ”
  &&  “ (cur_key <> key) ”
  &&  “ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k_2 : K), (entails_emp (storeK (x) (k_2)) ) ”
  &&  “ (key_eq k cur_k ) ”
  &&  “ (retval = 1) ”
  &&  “ (rest = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  “ (node <> 0) ”
  &&  “ (0 < cap) ”
  &&  “ (((@Zlength Z) (ptrs)) = cap) ”
  &&  “ (((@Zlength (@list (K * V))) (buckets)) = cap) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  “ ((@buckets_abs K V) key_eq buckets m ) ”
  &&  “ ((@buckets_hash K V) key_hash cap buckets ) ”
  &&  “ ((@buckets_unique K V) key_eq buckets ) ”
  &&  “ (0 <= (key_hash (k))) ”
  &&  “ (index = ((key_hash (k)) % ( cap ) )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (((@Znth (@list (K * V))) (index) (buckets) ((@nil (K * V)))) = ((@app (K * V)) (pre) (rest))) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ forall (pk : K), forall (pv : V), (((@In (K * V)) ((@pair K V) (pk) (pv)) pre ) -> ~((key_eq k pk ))) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK key k )
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "hash")) # Ptr  |-> hash)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "equal")) # Ptr  |-> equal)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "key_free")) # Ptr  |-> key_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "value_free")) # Ptr  |-> value_free)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "capacity")) # UInt  |-> cap)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks)
  **  (PtrArray.missing_i bucks index 0 cap ptrs )
  **  ((node_ref) # Ptr  |-> cur_next)
  **  ((@ht_bucket_chains_except K V) storeK storeV index ptrs buckets )
  **  ((@ht_chain_bseg K V) storeK storeV (bucks + (index * sizeof(PTR) ) ) node_ref pre )
  **  ((removed) # Int  |->_)
&&
((func_ptr_spec equal (fun F =>
ALL (lhs_k: K),
ALL (rhs_k: K),
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  ((storeK lhs lhs_k )
  **  (storeK rhs rhs_k )))
  (fun '((_ as lhs), (_ as rhs)) retval_2 =>
(orp
  (“ (key_eq lhs_k rhs_k ) ”
  &&  “ (retval_2 = 1) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))
  (“ ~((key_eq lhs_k rhs_k )) ”
  &&  “ (retval_2 = 0) ”
  &&  (storeK lhs lhs_k )
  **  (storeK rhs rhs_k ))))
  F))
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free))))
.

Definition ht_remove_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.ht_remove_default_entail_key_eq_is_eq CEnv.

Definition ht_find_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.ht_find_default_entail_key_eq_is_eq CEnv.

Definition ht_add_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.ht_add_default_entail_key_eq_is_eq CEnv.

Definition ht_init_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.ht_init_default_entail_key_eq_is_eq CEnv.

Module Type VC_Correct.

Include SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.Spec_Correct.

Axiom proof_of_entails_emp_unfold_return_wit_1 : entails_emp_unfold_return_wit_1.
Axiom proof_of_ht_specs_get_hash_spec_return_wit_1 : ht_specs_get_hash_spec_return_wit_1.
Axiom proof_of_ht_specs_get_equal_spec_return_wit_1 : ht_specs_get_equal_spec_return_wit_1.
Axiom proof_of_ht_specs_get_key_free_spec_return_wit_1 : ht_specs_get_key_free_spec_return_wit_1.
Axiom proof_of_ht_specs_get_value_free_spec_return_wit_1 : ht_specs_get_value_free_spec_return_wit_1.
Axiom proof_of_ht_store_map_unfold_return_wit_1 : ht_store_map_unfold_return_wit_1.
Axiom proof_of_ht_bucket_chains_split_Znth_return_wit_1 : ht_bucket_chains_split_Znth_return_wit_1.
Axiom proof_of_ht_chain_nonnull_unfold_return_wit_1 : ht_chain_nonnull_unfold_return_wit_1.
Axiom proof_of_ht_ptr_equal_safety_wit_1 : ht_ptr_equal_safety_wit_1.
Axiom proof_of_ht_ptr_equal_safety_wit_2 : ht_ptr_equal_safety_wit_2.
Axiom proof_of_ht_ptr_equal_return_wit_1 : ht_ptr_equal_return_wit_1.
Axiom proof_of_ht_ptr_equal_return_wit_2 : ht_ptr_equal_return_wit_2.
Axiom proof_of_ht_int_hash_safety_wit_1 : ht_int_hash_safety_wit_1.
Axiom proof_of_ht_int_hash_safety_wit_2 : ht_int_hash_safety_wit_2.
Axiom proof_of_ht_int_hash_return_wit_1 : ht_int_hash_return_wit_1.
Axiom proof_of_ht_init_return_wit_1 : ht_init_return_wit_1.
Axiom proof_of_ht_init_partial_solve_wit_1 : ht_init_partial_solve_wit_1.
Axiom proof_of_ht_add_safety_wit_1 : ht_add_safety_wit_1.
Axiom proof_of_ht_add_safety_wit_2 : ht_add_safety_wit_2.
Axiom proof_of_ht_add_safety_wit_3 : ht_add_safety_wit_3.
Axiom proof_of_ht_add_safety_wit_4 : ht_add_safety_wit_4.
Axiom proof_of_ht_add_safety_wit_5 : ht_add_safety_wit_5.
Axiom proof_of_ht_add_safety_wit_6 : ht_add_safety_wit_6.
Axiom proof_of_ht_add_safety_wit_7 : ht_add_safety_wit_7.
Axiom proof_of_ht_add_safety_wit_8 : ht_add_safety_wit_8.
Axiom proof_of_ht_add_safety_wit_9 : ht_add_safety_wit_9.
Axiom proof_of_ht_add_safety_wit_10 : ht_add_safety_wit_10.
Axiom proof_of_ht_add_safety_wit_11 : ht_add_safety_wit_11.
Axiom proof_of_ht_add_safety_wit_12 : ht_add_safety_wit_12.
Axiom proof_of_ht_add_safety_wit_13 : ht_add_safety_wit_13.
Axiom proof_of_ht_add_safety_wit_14 : ht_add_safety_wit_14.
Axiom proof_of_ht_add_safety_wit_15 : ht_add_safety_wit_15.
Axiom proof_of_ht_add_safety_wit_16 : ht_add_safety_wit_16.
Axiom proof_of_ht_add_safety_wit_17 : ht_add_safety_wit_17.
Axiom proof_of_ht_add_safety_wit_18 : ht_add_safety_wit_18.
Axiom proof_of_ht_add_safety_wit_19 : ht_add_safety_wit_19.
Axiom proof_of_ht_add_safety_wit_20 : ht_add_safety_wit_20.
Axiom proof_of_ht_add_safety_wit_21 : ht_add_safety_wit_21.
Axiom proof_of_ht_add_safety_wit_22 : ht_add_safety_wit_22.
Axiom proof_of_ht_add_safety_wit_23 : ht_add_safety_wit_23.
Axiom proof_of_ht_add_safety_wit_24 : ht_add_safety_wit_24.
Axiom proof_of_ht_add_entail_wit_1 : ht_add_entail_wit_1.
Axiom proof_of_ht_add_entail_wit_2 : ht_add_entail_wit_2.
Axiom proof_of_ht_add_entail_wit_3_1 : ht_add_entail_wit_3_1.
Axiom proof_of_ht_add_entail_wit_3_2 : ht_add_entail_wit_3_2.
Axiom proof_of_ht_add_entail_wit_4_1 : ht_add_entail_wit_4_1.
Axiom proof_of_ht_add_entail_wit_4_2 : ht_add_entail_wit_4_2.
Axiom proof_of_ht_add_entail_wit_5 : ht_add_entail_wit_5.
Axiom proof_of_ht_add_return_wit_1 : ht_add_return_wit_1.
Axiom proof_of_ht_add_return_wit_2 : ht_add_return_wit_2.
Axiom proof_of_ht_add_return_wit_3 : ht_add_return_wit_3.
Axiom proof_of_ht_add_return_wit_4 : ht_add_return_wit_4.
Axiom proof_of_ht_add_return_wit_5 : ht_add_return_wit_5.
Axiom proof_of_ht_add_return_wit_6 : ht_add_return_wit_6.
Axiom proof_of_ht_add_return_wit_7 : ht_add_return_wit_7.
Axiom proof_of_ht_add_return_wit_8 : ht_add_return_wit_8.
Axiom proof_of_ht_add_return_wit_9 : ht_add_return_wit_9.
Axiom proof_of_ht_add_return_wit_10 : ht_add_return_wit_10.
Axiom proof_of_ht_add_return_wit_11 : ht_add_return_wit_11.
Axiom proof_of_ht_add_return_wit_12 : ht_add_return_wit_12.
Axiom proof_of_ht_add_return_wit_13 : ht_add_return_wit_13.
Axiom proof_of_ht_add_return_wit_14 : ht_add_return_wit_14.
Axiom proof_of_ht_add_return_wit_15 : ht_add_return_wit_15.
Axiom proof_of_ht_add_return_wit_16 : ht_add_return_wit_16.
Axiom proof_of_ht_add_return_wit_17 : ht_add_return_wit_17.
Axiom proof_of_ht_add_partial_solve_wit_1 : ht_add_partial_solve_wit_1.
Axiom proof_of_ht_add_partial_solve_wit_2 : ht_add_partial_solve_wit_2.
Axiom proof_of_ht_add_partial_solve_wit_3 : ht_add_partial_solve_wit_3.
Axiom proof_of_ht_add_partial_solve_wit_4 : ht_add_partial_solve_wit_4.
Axiom proof_of_ht_add_partial_solve_wit_5 : ht_add_partial_solve_wit_5.
Axiom proof_of_ht_add_partial_solve_wit_6 : ht_add_partial_solve_wit_6.
Axiom proof_of_ht_add_partial_solve_wit_7 : ht_add_partial_solve_wit_7.
Axiom proof_of_ht_add_partial_solve_wit_8 : ht_add_partial_solve_wit_8.
Axiom proof_of_ht_add_partial_solve_wit_9 : ht_add_partial_solve_wit_9.
Axiom proof_of_ht_add_partial_solve_wit_10 : ht_add_partial_solve_wit_10.
Axiom proof_of_ht_add_partial_solve_wit_11 : ht_add_partial_solve_wit_11.
Axiom proof_of_ht_add_partial_solve_wit_12 : ht_add_partial_solve_wit_12.
Axiom proof_of_ht_add_partial_solve_wit_13 : ht_add_partial_solve_wit_13.
Axiom proof_of_ht_add_partial_solve_wit_14 : ht_add_partial_solve_wit_14.
Axiom proof_of_ht_add_partial_solve_wit_15 : ht_add_partial_solve_wit_15.
Axiom proof_of_ht_add_partial_solve_wit_16 : ht_add_partial_solve_wit_16.
Axiom proof_of_ht_add_partial_solve_wit_17 : ht_add_partial_solve_wit_17.
Axiom proof_of_ht_add_partial_solve_wit_18 : ht_add_partial_solve_wit_18.
Axiom proof_of_ht_add_partial_solve_wit_19 : ht_add_partial_solve_wit_19.
Axiom proof_of_ht_add_partial_solve_wit_20 : ht_add_partial_solve_wit_20.
Axiom proof_of_ht_add_partial_solve_wit_21 : ht_add_partial_solve_wit_21.
Axiom proof_of_ht_add_partial_solve_wit_22 : ht_add_partial_solve_wit_22.
Axiom proof_of_ht_add_which_implies_wit_1 : ht_add_which_implies_wit_1.
Axiom proof_of_ht_find_safety_wit_1 : ht_find_safety_wit_1.
Axiom proof_of_ht_find_safety_wit_2 : ht_find_safety_wit_2.
Axiom proof_of_ht_find_safety_wit_3 : ht_find_safety_wit_3.
Axiom proof_of_ht_find_safety_wit_4 : ht_find_safety_wit_4.
Axiom proof_of_ht_find_safety_wit_5 : ht_find_safety_wit_5.
Axiom proof_of_ht_find_safety_wit_6 : ht_find_safety_wit_6.
Axiom proof_of_ht_find_safety_wit_7 : ht_find_safety_wit_7.
Axiom proof_of_ht_find_entail_wit_1 : ht_find_entail_wit_1.
Axiom proof_of_ht_find_entail_wit_2 : ht_find_entail_wit_2.
Axiom proof_of_ht_find_entail_wit_3_1 : ht_find_entail_wit_3_1.
Axiom proof_of_ht_find_entail_wit_3_2 : ht_find_entail_wit_3_2.
Axiom proof_of_ht_find_entail_wit_4_1 : ht_find_entail_wit_4_1.
Axiom proof_of_ht_find_entail_wit_4_2 : ht_find_entail_wit_4_2.
Axiom proof_of_ht_find_entail_wit_5 : ht_find_entail_wit_5.
Axiom proof_of_ht_find_return_wit_1 : ht_find_return_wit_1.
Axiom proof_of_ht_find_return_wit_2 : ht_find_return_wit_2.
Axiom proof_of_ht_find_partial_solve_wit_1 : ht_find_partial_solve_wit_1.
Axiom proof_of_ht_find_partial_solve_wit_2 : ht_find_partial_solve_wit_2.
Axiom proof_of_ht_find_partial_solve_wit_3 : ht_find_partial_solve_wit_3.
Axiom proof_of_ht_find_partial_solve_wit_4 : ht_find_partial_solve_wit_4.
Axiom proof_of_ht_find_partial_solve_wit_5 : ht_find_partial_solve_wit_5.
Axiom proof_of_ht_find_partial_solve_wit_6 : ht_find_partial_solve_wit_6.
Axiom proof_of_ht_find_partial_solve_wit_7 : ht_find_partial_solve_wit_7.
Axiom proof_of_ht_find_partial_solve_wit_8 : ht_find_partial_solve_wit_8.
Axiom proof_of_ht_find_partial_solve_wit_9 : ht_find_partial_solve_wit_9.
Axiom proof_of_ht_find_which_implies_wit_1 : ht_find_which_implies_wit_1.
Axiom proof_of_ht_remove_safety_wit_1 : ht_remove_safety_wit_1.
Axiom proof_of_ht_remove_safety_wit_2 : ht_remove_safety_wit_2.
Axiom proof_of_ht_remove_safety_wit_3 : ht_remove_safety_wit_3.
Axiom proof_of_ht_remove_safety_wit_4 : ht_remove_safety_wit_4.
Axiom proof_of_ht_remove_safety_wit_5 : ht_remove_safety_wit_5.
Axiom proof_of_ht_remove_safety_wit_6 : ht_remove_safety_wit_6.
Axiom proof_of_ht_remove_safety_wit_7 : ht_remove_safety_wit_7.
Axiom proof_of_ht_remove_safety_wit_8 : ht_remove_safety_wit_8.
Axiom proof_of_ht_remove_safety_wit_9 : ht_remove_safety_wit_9.
Axiom proof_of_ht_remove_safety_wit_10 : ht_remove_safety_wit_10.
Axiom proof_of_ht_remove_safety_wit_11 : ht_remove_safety_wit_11.
Axiom proof_of_ht_remove_safety_wit_12 : ht_remove_safety_wit_12.
Axiom proof_of_ht_remove_safety_wit_13 : ht_remove_safety_wit_13.
Axiom proof_of_ht_remove_safety_wit_14 : ht_remove_safety_wit_14.
Axiom proof_of_ht_remove_entail_wit_1 : ht_remove_entail_wit_1.
Axiom proof_of_ht_remove_entail_wit_2 : ht_remove_entail_wit_2.
Axiom proof_of_ht_remove_entail_wit_3_1 : ht_remove_entail_wit_3_1.
Axiom proof_of_ht_remove_entail_wit_3_2 : ht_remove_entail_wit_3_2.
Axiom proof_of_ht_remove_entail_wit_4_1 : ht_remove_entail_wit_4_1.
Axiom proof_of_ht_remove_entail_wit_4_2 : ht_remove_entail_wit_4_2.
Axiom proof_of_ht_remove_entail_wit_5 : ht_remove_entail_wit_5.
Axiom proof_of_ht_remove_return_wit_1 : ht_remove_return_wit_1.
Axiom proof_of_ht_remove_return_wit_2 : ht_remove_return_wit_2.
Axiom proof_of_ht_remove_return_wit_3 : ht_remove_return_wit_3.
Axiom proof_of_ht_remove_return_wit_4 : ht_remove_return_wit_4.
Axiom proof_of_ht_remove_return_wit_5 : ht_remove_return_wit_5.
Axiom proof_of_ht_remove_partial_solve_wit_1 : ht_remove_partial_solve_wit_1.
Axiom proof_of_ht_remove_partial_solve_wit_2 : ht_remove_partial_solve_wit_2.
Axiom proof_of_ht_remove_partial_solve_wit_3 : ht_remove_partial_solve_wit_3.
Axiom proof_of_ht_remove_partial_solve_wit_4 : ht_remove_partial_solve_wit_4.
Axiom proof_of_ht_remove_partial_solve_wit_5 : ht_remove_partial_solve_wit_5.
Axiom proof_of_ht_remove_partial_solve_wit_6 : ht_remove_partial_solve_wit_6.
Axiom proof_of_ht_remove_partial_solve_wit_7 : ht_remove_partial_solve_wit_7.
Axiom proof_of_ht_remove_partial_solve_wit_8 : ht_remove_partial_solve_wit_8.
Axiom proof_of_ht_remove_partial_solve_wit_9 : ht_remove_partial_solve_wit_9.
Axiom proof_of_ht_remove_partial_solve_wit_10 : ht_remove_partial_solve_wit_10.
Axiom proof_of_ht_remove_partial_solve_wit_11 : ht_remove_partial_solve_wit_11.
Axiom proof_of_ht_remove_partial_solve_wit_12 : ht_remove_partial_solve_wit_12.
Axiom proof_of_ht_remove_partial_solve_wit_13 : ht_remove_partial_solve_wit_13.

End VC_Correct.
