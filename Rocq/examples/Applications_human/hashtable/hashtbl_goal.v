From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_c_program.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_strategy_goal.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_strategy_proof.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_c_program_spec.
Import hashtbl_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_lib.
Local Open Scope sac_scope.

(*----- Function create_bucks -----*)

Definition create_bucks_safety_wit_1 :=
forall (h: Z) (retval: Z) (content: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (bucket_cells_nonnull retval )),
  (PtrArray.full retval 211 content )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_bucks_safety_wit_2 :=
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 211)) (PreH3 : (bucket_cells_nonnull bucks_base )) (PreH4 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH5 : (retval <> 0)) (PreH6 : (bucket_cells_nonnull retval )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 content )
  **  ((( &( "h" ) )) # Ptr  |-> h)
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition create_bucks_safety_wit_3 :=
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 content )
  **  ((( &( "h" ) )) # Ptr  |-> h)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_bucks_safety_wit_4 :=
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  (PtrArray.full bucks_base 211 ((@replace_Znth Z) (i) (0) (content)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  ((( &( "h" ) )) # Ptr  |-> h)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition create_bucks_safety_wit_5 :=
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  (PtrArray.full bucks_base 211 ((@replace_Znth Z) (i) (0) (content)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  ((( &( "h" ) )) # Ptr  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition create_bucks_entail_wit_1 :=
(
forall (h: Z) (retval: Z) (content: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (bucket_cells_nonnull retval )),
  (PtrArray.full retval 211 content )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> retval)
|--
  EX (content_2: (@list Z))  (bucks_base: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 211) ”
  &&  “ (bucket_cells_nonnull bucks_base ) ”
  &&  “ (((@sublist Z) (0) (0) (content_2)) = (zeros (0))) ”
  &&  “ (retval <> 0) ”
  &&  “ (bucket_cells_nonnull retval ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 content_2 )
) \/
(
forall (retval: Z) (content: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (bucket_cells_nonnull retval )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (content)) = (zeros (0))) ”
  &&  emp
).

Definition create_bucks_entail_wit_1_split_goal_1 :=
forall (retval: Z) (content: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (bucket_cells_nonnull retval )),
  (((@sublist Z) (0) (0) (content)) = (zeros (0)))
.

Definition create_bucks_entail_wit_2 :=
(
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  (PtrArray.full bucks_base 211 ((@replace_Znth Z) (i) (0) (content)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
|--
  EX (content_2: (@list Z))  (bucks_base_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 211) ”
  &&  “ (bucket_cells_nonnull bucks_base_2 ) ”
  &&  “ (((@sublist Z) (0) ((i + 1 )) (content_2)) = (zeros ((i + 1 )))) ”
  &&  “ (retval <> 0) ”
  &&  “ (bucket_cells_nonnull retval ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base_2)
  **  (PtrArray.full bucks_base_2 211 content_2 )
) \/
(
forall (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (i) (0) (content)))) = (zeros ((i + 1 )))) ”
  &&  emp
).

Definition create_bucks_entail_wit_2_split_goal_1 :=
forall (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  (((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (i) (0) (content)))) = (zeros ((i + 1 ))))
.

Definition create_bucks_return_wit_1 :=
(
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 content )
|--
  EX (bucks_base_2: Z) ,
  “ (bucket_cells_nonnull bucks_base_2 ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base_2)
  **  (PtrArray.full bucks_base_2 211 (zeros (211)) )
) \/
(
forall (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  TT && emp 
|--
  “ (content = (zeros (211))) ”
  &&  emp
).

Definition create_bucks_return_wit_1_split_goal_1 :=
forall (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  (content = (zeros (211)))
.

Definition create_bucks_partial_solve_wit_1 :=
forall (bucks_random: Z) (h: Z) ,
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_random)
|--
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_random)
.

Definition create_bucks_partial_solve_wit_2 :=
forall (h: Z) (retval: Z) (content: (@list Z)) (bucks_base: Z) (i: Z)  (PreH1 : (i < 211)) (PreH2 : (0 <= i)) (PreH3 : (i <= 211)) (PreH4 : (bucket_cells_nonnull bucks_base )) (PreH5 : (((@sublist Z) (0) (i) (content)) = (zeros (i)))) (PreH6 : (retval <> 0)) (PreH7 : (bucket_cells_nonnull retval )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 content )
|--
  “ (i < 211) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 211) ”
  &&  “ (bucket_cells_nonnull bucks_base ) ”
  &&  “ (((@sublist Z) (0) (i) (content)) = (zeros (i))) ”
  &&  “ (retval <> 0) ”
  &&  “ (bucket_cells_nonnull retval ) ”
  &&  (((bucks_base + (i * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks_base i 0 211 content )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
.

(*----- Function init_hashtbl -----*)

Definition init_hashtbl_safety_wit_1 :=
forall (bucks_ph: Z) (top_ph: Z) (h: Z) ,
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition init_hashtbl_safety_wit_2 :=
forall (top_ph: Z) (h: Z) ,
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition init_hashtbl_return_wit_1 :=
(
forall (h: Z) (bucks_base: Z)  (PreH1 : (bucket_cells_nonnull bucks_base )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 (zeros (211)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
|--
  (store_hash_skeleton h (@empty_map (@list Z) Z) )
) \/
(
forall (h: Z) (bucks_base: Z)  (PreH1 : (bucket_cells_nonnull bucks_base )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 (zeros (211)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
|--
  (store_hash_skeleton h (@empty_map (@list Z) Z) )
).

Definition init_hashtbl_return_wit_1_split_goal_spatial :=
forall (h: Z) (bucks_base: Z)  (PreH1 : (bucket_cells_nonnull bucks_base )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 (zeros (211)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
|--
  (store_hash_skeleton h (@empty_map (@list Z) Z) )
.

Definition init_hashtbl_partial_solve_wit_1 :=
forall (h: Z) ,
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
|--
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
.

(*----- Function create_hashtbl -----*)

Definition create_hashtbl_entail_wit_1 :=
forall (retval: Z) (bucks_ph: Z) (top_ph: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
|--
  EX (bucks_ph_2: Z)  (top_ph_2: Z) ,
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
.

Definition create_hashtbl_return_wit_1 :=
(
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
|--
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
  **  ((@store_map Z Z) store_uint (@empty_map Z Z) )
) \/
(
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
|--
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
  **  ((@store_map Z Z) store_uint (@empty_map Z Z) )
).

Definition create_hashtbl_return_wit_1_split_goal_spatial :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
|--
  (store_hash_skeleton retval (@empty_map (@list Z) Z) )
  **  ((@store_map Z Z) store_uint (@empty_map Z Z) )
.

Definition create_hashtbl_partial_solve_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition create_hashtbl_partial_solve_wit_2 :=
forall (retval: Z) (bucks_ph: Z) (top_ph: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
|--
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
.

(*----- Function hashtbl_add -----*)

Definition hashtbl_add_safety_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  (store_string key k )
  **  ((( &( "buc" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # UInt  |-> val)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (211 <> 0) ”
.

Definition hashtbl_add_safety_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  (store_string key k )
  **  ((( &( "buc" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # UInt  |-> val)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_add_safety_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH3 : (0 <= (retval % ( 211 ) ))) (PreH4 : ((retval % ( 211 ) ) < 211)) (PreH5 : (0 <= retval)) (PreH6 : (retval <= UINT_MAX)) (PreH7 : (retval = (hash_string_k (k)))) (PreH8 : (node_value_map m_node m1 )) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (bucket_cells_nonnull bucks_ph )) (PreH13 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((( &( "ind" ) )) # UInt  |-> (retval % ( 211 ) ))
  **  (store_string key k )
  **  ((( &( "buc" ) )) # Ptr  |-> retval_2)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # UInt  |-> val)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_add_safety_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH3 : (0 <= (retval % ( 211 ) ))) (PreH4 : ((retval % ( 211 ) ) < 211)) (PreH5 : (0 <= retval)) (PreH6 : (retval <= UINT_MAX)) (PreH7 : (retval = (hash_string_k (k)))) (PreH8 : (node_value_map m_node m1 )) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (bucket_cells_nonnull bucks_ph )) (PreH13 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((( &( "ind" ) )) # UInt  |-> (retval % ( 211 ) ))
  **  (store_string key k )
  **  ((( &( "buc" ) )) # Ptr  |-> retval_2)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "val" ) )) # UInt  |-> val)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_add_entail_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  TT && emp 
|--
  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  emp
).

Definition hashtbl_add_entail_wit_1_split_goal_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  ((retval % ( 211 ) ) < 211)
.

Definition hashtbl_add_entail_wit_1_split_goal_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : ((m1 (k)) = (@None Z))),
  (0 <= (retval % ( 211 ) ))
.

Definition hashtbl_add_return_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (top_ph = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH4 : (0 <= (retval % ( 211 ) ))) (PreH5 : ((retval % ( 211 ) ) < 211)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (retval = (hash_string_k (k)))) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (contain_all_addrs m_node l )) (PreH11 : (repr_all_heads lh b )) (PreH12 : (contain_all_correct_addrs m_node b )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) ((retval % ( 211 ) )) (retval_2) (lh)) )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (p: Z) ,
  (store_hash_skeleton h (KP.insert_map (m1) (k) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((@store_map Z Z) store_uint (PV.insert_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) (val)) )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (val <= UINT_MAX)) (PreH2 : (val >= 0)) (PreH3 : (top_ph = 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH6 : (0 <= (retval % ( 211 ) ))) (PreH7 : ((retval % ( 211 ) ) < 211)) (PreH8 : (0 <= retval)) (PreH9 : (retval <= UINT_MAX)) (PreH10 : (retval = (hash_string_k (k)))) (PreH11 : (node_value_map m_node m1 )) (PreH12 : (contain_all_addrs m_node l )) (PreH13 : (repr_all_heads lh b )) (PreH14 : (contain_all_correct_addrs m_node b )) (PreH15 : (bucket_cells_nonnull bucks_ph )) (PreH16 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) ((retval % ( 211 ) )) (retval_2) (lh)) )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (p: Z) ,
  (store_hash_skeleton h (KP.insert_map (m1) (k) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((@store_map Z Z) store_uint (PV.insert_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) (val)) )
).

Definition hashtbl_add_return_wit_2 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z) (top_down: Z) (l_tail: (@list Z))  (PreH1 : (l = ((@cons Z) (top_ph) (l_tail)))) (PreH2 : (top_ph <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (0 <= (retval % ( 211 ) ))) (PreH6 : ((retval % ( 211 ) ) < 211)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= UINT_MAX)) (PreH9 : (retval = (hash_string_k (k)))) (PreH10 : (node_value_map m_node m1 )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b )) (PreH13 : (contain_all_correct_addrs m_node b )) (PreH14 : (bucket_cells_nonnull bucks_ph )) (PreH15 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) ((retval % ( 211 ) )) (retval_2) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (p: Z) ,
  (store_hash_skeleton h (KP.insert_map (m1) (k) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((@store_map Z Z) store_uint (PV.insert_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) (val)) )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z) (top_down: Z) (l_tail: (@list Z))  (PreH1 : (val <= UINT_MAX)) (PreH2 : (val >= 0)) (PreH3 : (l = ((@cons Z) (top_ph) (l_tail)))) (PreH4 : (top_ph <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH7 : (0 <= (retval % ( 211 ) ))) (PreH8 : ((retval % ( 211 ) ) < 211)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= UINT_MAX)) (PreH11 : (retval = (hash_string_k (k)))) (PreH12 : (node_value_map m_node m1 )) (PreH13 : (contain_all_addrs m_node l )) (PreH14 : (repr_all_heads lh b )) (PreH15 : (contain_all_correct_addrs m_node b )) (PreH16 : (bucket_cells_nonnull bucks_ph )) (PreH17 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) ((retval % ( 211 ) )) (retval_2) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (p: Z) ,
  (store_hash_skeleton h (KP.insert_map (m1) (k) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((@store_map Z Z) store_uint (PV.insert_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) (val)) )
).

Definition hashtbl_add_partial_solve_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z)  (PreH1 : ((m1 (k)) = (@None Z))),
  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
|--
  “ ((m1 (k)) = (@None Z)) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
.

Definition hashtbl_add_partial_solve_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z)))))  (PreH1 : (node_value_map m_node m1 )) (PreH2 : (contain_all_addrs m_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m_node b )) (PreH5 : (bucket_cells_nonnull bucks_ph )) (PreH6 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
|--
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= (retval % ( 211 ) ))) (PreH2 : ((retval % ( 211 ) ) < 211)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT_MAX)) (PreH5 : (retval = (hash_string_k (k)))) (PreH6 : (node_value_map m_node m1 )) (PreH7 : (contain_all_addrs m_node l )) (PreH8 : (repr_all_heads lh b )) (PreH9 : (contain_all_correct_addrs m_node b )) (PreH10 : (bucket_cells_nonnull bucks_ph )) (PreH11 : ((m1 (k)) = (@None Z))),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (top_ph <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH4 : (0 <= (retval % ( 211 ) ))) (PreH5 : ((retval % ( 211 ) ) < 211)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (retval = (hash_string_k (k)))) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (contain_all_addrs m_node l )) (PreH11 : (repr_all_heads lh b )) (PreH12 : (contain_all_correct_addrs m_node b )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (top_ph <> 0) ”
  &&  “ (top_ph <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  (dll top_ph 0 l )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z) (top_down: Z) (l_tail: (@list Z))  (PreH1 : (l = ((@cons Z) (top_ph) (l_tail)))) (PreH2 : (top_ph <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (0 <= (retval % ( 211 ) ))) (PreH6 : ((retval % ( 211 ) ) < 211)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= UINT_MAX)) (PreH9 : (retval = (hash_string_k (k)))) (PreH10 : (node_value_map m_node m1 )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b )) (PreH13 : (contain_all_correct_addrs m_node b )) (PreH14 : (bucket_cells_nonnull bucks_ph )) (PreH15 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (l = ((@cons Z) (top_ph) (l_tail))) ”
  &&  “ (top_ph <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (top_ph = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH4 : (0 <= (retval % ( 211 ) ))) (PreH5 : ((retval % ( 211 ) ) < 211)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (retval = (hash_string_k (k)))) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (contain_all_addrs m_node l )) (PreH11 : (repr_all_heads lh b )) (PreH12 : (contain_all_correct_addrs m_node b )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : ((m1 (k)) = (@None Z))),
  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (top_ph = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z)  (PreH1 : (top_ph = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH4 : (0 <= (retval % ( 211 ) ))) (PreH5 : ((retval % ( 211 ) ) < 211)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (retval = (hash_string_k (k)))) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (contain_all_addrs m_node l )) (PreH11 : (repr_all_heads lh b )) (PreH12 : (contain_all_correct_addrs m_node b )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 lh )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (top_ph = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_partial_solve_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (val: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z) (retval_2: Z) (top_down: Z) (l_tail: (@list Z))  (PreH1 : (l = ((@cons Z) (top_ph) (l_tail)))) (PreH2 : (top_ph <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (0 <= (retval % ( 211 ) ))) (PreH6 : ((retval % ( 211 ) ) < 211)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= UINT_MAX)) (PreH9 : (retval = (hash_string_k (k)))) (PreH10 : (node_value_map m_node m1 )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b )) (PreH13 : (contain_all_correct_addrs m_node b )) (PreH14 : (bucket_cells_nonnull bucks_ph )) (PreH15 : ((m1 (k)) = (@None Z))),
  (PtrArray.full bucks_ph 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (l = ((@cons Z) (top_ph) (l_tail))) ”
  &&  “ (top_ph <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((m1 (k)) = (@None Z)) ”
  &&  (((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> retval_2)
  **  (dll top_down top_ph l_tail )
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth (retval % ( 211 ) ) lh 0))
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (retval_2) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_add_which_implies_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (top_ph: Z)  (bucks_ph: Z)  (l: (@list Z))  (lh: (@list Z))  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (top_ph: Z)  (bucks_ph: Z)  (l: (@list Z))  (lh: (@list Z))  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
).

Definition hashtbl_add_which_implies_wit_2 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (top_ph: Z) (l: (@list Z)) (h: Z)  (PreH1 : (top_ph <> 0)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  (dll top_ph 0 l )
|--
  EX (top_down: Z)  (l_tail: (@list Z)) ,
  “ (l = ((@cons Z) (top_ph) (l_tail))) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dll top_down top_ph l_tail )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (top_ph: Z) (l: (@list Z))  (PreH1 : (top_ph <> 0)),
  (dll top_ph 0 l )
|--
  EX (top_down: Z)  (l_tail: (@list Z)) ,
  “ (l = ((@cons Z) (top_ph) (l_tail))) ”
  &&  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_down)
  **  ((&(((RE_const (top_ph) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dll top_down top_ph l_tail )
).

(*----- Function hashtbl_find -----*)

Definition hashtbl_find_safety_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
|--
  “ (211 <> 0) ”
.

Definition hashtbl_find_safety_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_find_safety_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (0 <= ind)) (PreH2 : (ind < 211)) (PreH3 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH4 : (map_composable m1 m2 )) (PreH5 : (node_value_map m_node m1 )) (PreH6 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH7 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH8 : (contain_all_addrs m_node l )) (PreH9 : (repr_all_heads lh b )) (PreH10 : (contain_all_correct_addrs m_node b )) (PreH11 : (not_key k l1 m_node )) (PreH12 : (bucket_cells_nonnull bucks_ph )) (PreH13 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_find_safety_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval = 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ False ”
.

Definition hashtbl_find_safety_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval = 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ False ”
.

Definition hashtbl_find_safety_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ False ”
.

Definition hashtbl_find_safety_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ False ”
.

Definition hashtbl_find_safety_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (p_next) (lh)))) )
  **  ((( &( "b" ) )) # Ptr  |-> i_v)
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_find_safety_wit_9 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (h_val) (lh)))) )
  **  ((( &( "b" ) )) # Ptr  |-> i_v)
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (h_val) (lh)) 0))
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_find_safety_wit_10 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v = 0)) (PreH2 : (0 <= ind)) (PreH3 : (ind < 211)) (PreH4 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH5 : (map_composable m1 m2 )) (PreH6 : (node_value_map m_node m1 )) (PreH7 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH8 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (not_key k l1 m_node )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_find_safety_wit_11 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v = 0)) (PreH2 : (0 <= ind)) (PreH3 : (ind < 211)) (PreH4 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH5 : (map_composable m1 m2 )) (PreH6 : (node_value_map m_node m1 )) (PreH7 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH8 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (not_key k l1 m_node )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "valid" ) )) # Ptr  |-> valid)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_find_entail_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
|--
  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  TT && emp 
|--
  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  emp
).

Definition hashtbl_find_entail_wit_1_split_goal_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  ((retval % ( 211 ) ) < 211)
.

Definition hashtbl_find_entail_wit_1_split_goal_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m1 )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m_node b )) (PreH8 : (bucket_cells_nonnull bucks_ph )) (PreH9 : (map_composable m1 m2 )),
  (0 <= (retval % ( 211 ) ))
.

Definition hashtbl_find_entail_wit_2 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= (retval % ( 211 ) ))) (PreH2 : ((retval % ( 211 ) ) < 211)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT_MAX)) (PreH5 : (retval = (hash_string_k (k)))) (PreH6 : (node_value_map m_node m1 )) (PreH7 : (contain_all_addrs m_node l )) (PreH8 : (repr_all_heads lh b )) (PreH9 : (contain_all_correct_addrs m_node b )) (PreH10 : (bucket_cells_nonnull bucks_ph )) (PreH11 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l1: (@list Z))  (l2: (@list Z))  (top_ph_2: Z)  (bucks_ph_2: Z)  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (i_v: Z) ,
  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph_2 ) ”
  &&  “ ((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  (dll top_ph_2 0 l_2 )
  **  (PtrArray.missing_i bucks_ph_2 (retval % ( 211 ) ) 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 (retval % ( 211 ) ) )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sllbseg (bucks_ph_2 + ((retval % ( 211 ) ) * sizeof(PTR))) (bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR))) l1 )
  **  (((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= (retval % ( 211 ) ))) (PreH2 : ((retval % ( 211 ) ) < 211)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT_MAX)) (PreH5 : (retval = (hash_string_k (k)))) (PreH6 : (node_value_map m_node m1 )) (PreH7 : (contain_all_addrs m_node l )) (PreH8 : (repr_all_heads lh b )) (PreH9 : (contain_all_correct_addrs m_node b )) (PreH10 : (bucket_cells_nonnull bucks_ph )) (PreH11 : (map_composable m1 m2 )),
  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh )
  **  (dll top_ph 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l2: (@list Z))  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z))))) ,
  “ ((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) (((@app Z) ((@nil Z)) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) ((@nil Z)) (l2))) (0)) = ((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k (@nil Z) m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ ((bucks_ph + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  (dll top_ph 0 l_2 )
  **  (PtrArray.missing_i bucks_ph (retval % ( 211 ) ) 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 (retval % ( 211 ) ) )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sll (Znth (retval % ( 211 ) ) lh 0) l2 )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_find_entail_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v <> 0)) (PreH2 : (0 <= ind)) (PreH3 : (ind < 211)) (PreH4 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH5 : (map_composable m1 m2 )) (PreH6 : (node_value_map m_node m1 )) (PreH7 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH8 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (not_key k l1 m_node )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : (i <> 0)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
|--
  (EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l2_2: (@list Z))  (top_ph_2: Z)  (bucks_ph_2: Z)  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (kp: Z)  (vp: Z)  (p_next: Z)  (k_cur: (@list Z))  (l_tail: (@list Z))  (i_v_2: Z)  (h_val: Z)  (t_l1: (@list Z)) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ (l2_2 = ((@cons Z) (i_v_2) (l_tail))) ”
  &&  “ ((m_node_2 (k_cur)) = ((@Some Z) (i_v_2))) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l2_2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l2_2))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (l1_2 <> (@nil Z)) ”
  &&  “ (l1_2 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph_2 ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  ((i) # Ptr  |-> i_v_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  (dll top_ph_2 0 l_2 )
  **  (PtrArray.missing_i bucks_ph_2 ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  (((bucks_ph_2 + (ind * sizeof(PTR)))) # Ptr  |-> h_val)
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val") )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (store_string kp k_cur )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node_2 k_cur )
  **  (sll p_next l_tail ))
  ||
  (EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l2_2: (@list Z))  (top_ph_2: Z)  (bucks_ph_2: Z)  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (kp: Z)  (vp: Z)  (p_next: Z)  (k_cur: (@list Z))  (l_tail: (@list Z))  (i_v_3: Z) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ (l2_2 = ((@cons Z) (i_v_3) (l_tail))) ”
  &&  “ ((m_node_2 (k_cur)) = ((@Some Z) (i_v_3))) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l2_2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l2_2))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (l1_2 = (@nil Z)) ”
  &&  “ (i = (bucks_ph_2 + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph_2 ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  ((i) # Ptr  |-> i_v_3)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  (dll top_ph_2 0 l_2 )
  **  (PtrArray.missing_i bucks_ph_2 ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  (sllbseg (bucks_ph_2 + (ind * sizeof(PTR))) i l1_2 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "val") )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_3) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (store_string kp k_cur )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node_2 k_cur )
  **  (sll p_next l_tail ))
.

Definition hashtbl_find_entail_wit_4_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval = 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval = 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_entail_wit_4_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval = 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (“ (retval = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval = 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
  ||
  (EX (i_v_2: Z)  (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v_2) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v_2))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval_2 = 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
.

Definition hashtbl_find_entail_wit_4_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval = 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_entail_wit_4_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval = 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (EX (i_v_2: Z)  (h_val: Z)  (t_l1: (@list Z))  (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v_2) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v_2))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval_2 = 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
  ||
  (“ (retval = 0) ”
  &&  “ (k <> k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
.

Definition hashtbl_find_entail_wit_5_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (“ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
  ||
  (EX (i_v_2: Z)  (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v_2) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v_2))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval_2 <> 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
.

Definition hashtbl_find_entail_wit_5_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_entail_wit_5_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (EX (i_v_2: Z)  (h_val: Z)  (t_l1: (@list Z))  (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v_2) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v_2))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval_2 <> 0) ”
  &&  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v_2) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
  ||
  (“ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail ))
.

Definition hashtbl_find_entail_wit_5_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_entail_wit_6_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval = 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l2_2: (@list Z))  (top_ph_2: Z)  (bucks_ph_2: Z)  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (i_v_2: Z) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l2_2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l2_2))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph_2 ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  (dll top_ph_2 0 l_2 )
  **  (PtrArray.missing_i bucks_ph_2 ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sllbseg (bucks_ph_2 + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l1_2 )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_2)
  **  (sll i_v_2 l2_2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (vp <= UINT_MAX)) (PreH2 : (vp >= 0)) (PreH3 : (retval = 0)) (PreH4 : (k <> k_cur)) (PreH5 : (0 <= ind)) (PreH6 : (ind < 211)) (PreH7 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH8 : (map_composable m1 m2 )) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH11 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH12 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH13 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH14 : (l1 <> (@nil Z))) (PreH15 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH16 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH17 : (contain_all_addrs m_node l )) (PreH18 : (repr_all_heads lh b )) (PreH19 : (contain_all_correct_addrs m_node b )) (PreH20 : (not_key k l1 m_node )) (PreH21 : (bucket_cells_nonnull bucks_ph )) (PreH22 : (i <> 0)) (PreH23 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH24 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH25 : (retval = 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z))))) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l_tail))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l_tail))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  (dll top_ph 0 l_2 )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l1_2 )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_find_entail_wit_6_2 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval = 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l2_2: (@list Z))  (top_ph_2: Z)  (bucks_ph_2: Z)  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (i_v_2: Z) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l2_2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l2_2))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph_2 ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph_2)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph_2)
  **  (dll top_ph_2 0 l_2 )
  **  (PtrArray.missing_i bucks_ph_2 ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sllbseg (bucks_ph_2 + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l1_2 )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_2)
  **  (sll i_v_2 l2_2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (vp <= UINT_MAX)) (PreH2 : (vp >= 0)) (PreH3 : (retval = 0)) (PreH4 : (k <> k_cur)) (PreH5 : (0 <= ind)) (PreH6 : (ind < 211)) (PreH7 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH8 : (map_composable m1 m2 )) (PreH9 : (node_value_map m_node m1 )) (PreH10 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH11 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH12 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH13 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH14 : (l1 = (@nil Z))) (PreH15 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH16 : (contain_all_addrs m_node l )) (PreH17 : (repr_all_heads lh b )) (PreH18 : (contain_all_correct_addrs m_node b )) (PreH19 : (not_key k l1 m_node )) (PreH20 : (bucket_cells_nonnull bucks_ph )) (PreH21 : (i <> 0)) (PreH22 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH23 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH24 : (retval = 0)),
  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l1_2: (@list Z))  (l_2: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z))))) ,
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node_2 m1 ) ”
  &&  “ ((b_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l1_2) (l_tail))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1_2) (l_tail))) (0)) = ((@Znth Z) (ind) (lh_2) (0))) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b_2 ) ”
  &&  “ (not_key k l1_2 m_node_2 ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  (dll top_ph 0 l_2 )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b_2 ind )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l1_2 )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_find_return_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v = 0)) (PreH2 : (0 <= ind)) (PreH3 : (ind < 211)) (PreH4 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH5 : (map_composable m1 m2 )) (PreH6 : (node_value_map m_node m1 )) (PreH7 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH8 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b )) (PreH11 : (contain_all_correct_addrs m_node b )) (PreH12 : (not_key k l1 m_node )) (PreH13 : (bucket_cells_nonnull bucks_ph )) (PreH14 : (i <> 0)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (0 = 0) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0))
  ||
  (EX (p: Z)  (v: Z) ,
  “ ((m1 (k)) = ((@Some Z) (p))) ”
  &&  “ ((m2 (p)) = ((@Some Z) (v))) ”
  &&  “ (0 = v) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 1))
.

Definition hashtbl_find_return_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (h_val) (lh)))) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |-> 1)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (h_val) (lh)) 0))
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (vp = 0) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0))
  ||
  (EX (p: Z)  (v: Z) ,
  “ ((m1 (k)) = ((@Some Z) (p))) ”
  &&  “ ((m2 (p)) = ((@Some Z) (v))) ”
  &&  “ (vp = v) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 1))
.

Definition hashtbl_find_return_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (p_next) (lh)))) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |-> 1)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (vp = 0) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0))
  ||
  (EX (p: Z)  (v: Z) ,
  “ ((m1 (k)) = ((@Some Z) (p))) ”
  &&  “ ((m2 (p)) = ((@Some Z) (v))) ”
  &&  “ (vp = v) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 1))
.

Definition hashtbl_find_partial_solve_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z)  (PreH1 : (map_composable m1 m2 )),
  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
|--
  “ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
.

Definition hashtbl_find_partial_solve_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z)))))  (PreH1 : (node_value_map m_node m1 )) (PreH2 : (contain_all_addrs m_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m_node b )) (PreH5 : (bucket_cells_nonnull bucks_ph )) (PreH6 : (map_composable m1 m2 )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
|--
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((valid) # Int  |->_)
.

Definition hashtbl_find_partial_solve_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z))  (PreH1 : (0 <= ind)) (PreH2 : (ind < 211)) (PreH3 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH4 : (map_composable m1 m2 )) (PreH5 : (node_value_map m_node m1 )) (PreH6 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH7 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH8 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH9 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH10 : (l1 <> (@nil Z))) (PreH11 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH12 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH13 : (contain_all_addrs m_node l )) (PreH14 : (repr_all_heads lh b )) (PreH15 : (contain_all_correct_addrs m_node b )) (PreH16 : (not_key k l1 m_node )) (PreH17 : (bucket_cells_nonnull bucks_ph )) (PreH18 : (i <> 0)) (PreH19 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))),
  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |-> h_val)
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (store_string kp k_cur )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |-> h_val)
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_partial_solve_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z)  (PreH1 : (0 <= ind)) (PreH2 : (ind < 211)) (PreH3 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH4 : (map_composable m1 m2 )) (PreH5 : (node_value_map m_node m1 )) (PreH6 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH7 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH8 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH9 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH10 : (l1 = (@nil Z))) (PreH11 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH12 : (contain_all_addrs m_node l )) (PreH13 : (repr_all_heads lh b )) (PreH14 : (contain_all_correct_addrs m_node b )) (PreH15 : (not_key k l1 m_node )) (PreH16 : (bucket_cells_nonnull bucks_ph )) (PreH17 : (i <> 0)) (PreH18 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))),
  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  (store_string key k )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (store_string kp k_cur )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_partial_solve_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (h_val) (lh)) 0))
  **  (PtrArray.missing_i bucks_ph ind 0 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_partial_solve_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |-> p_next)
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.missing_i bucks_ph ind 0 211 lh )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_partial_solve_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 = (@nil Z))) (PreH13 : (i = (bucks_ph + (ind * sizeof(PTR))))) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b )) (PreH16 : (contain_all_correct_addrs m_node b )) (PreH17 : (not_key k l1 m_node )) (PreH18 : (bucket_cells_nonnull bucks_ph )) (PreH19 : (i <> 0)) (PreH20 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH22 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (p_next) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ (i = (bucks_ph + (ind * sizeof(PTR)))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks_ph ind 0 211 ((@replace_Znth Z) (ind) (p_next) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg (bucks_ph + (ind * sizeof(PTR))) i l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_partial_solve_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (valid: Z) (m_node: ((@list Z) -> (@option Z))) (l1: (@list Z)) (l2: (@list Z)) (top_ph: Z) (bucks_ph: Z) (l: (@list Z)) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (kp: Z) (vp: Z) (p_next: Z) (k_cur: (@list Z)) (l_tail: (@list Z)) (ind: Z) (i: Z) (i_v: Z) (h_val: Z) (t_l1: (@list Z)) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_cur)) (PreH3 : (0 <= ind)) (PreH4 : (ind < 211)) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m_node m1 )) (PreH8 : (l2 = ((@cons Z) (i_v) (l_tail)))) (PreH9 : ((m_node (k_cur)) = ((@Some Z) (i_v)))) (PreH10 : ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2)))))))) (PreH11 : (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0)))) (PreH12 : (l1 <> (@nil Z))) (PreH13 : (l1 = ((@cons Z) (h_val) (t_l1)))) (PreH14 : (h_val = ((@Znth Z) (ind) (lh) (0)))) (PreH15 : (contain_all_addrs m_node l )) (PreH16 : (repr_all_heads lh b )) (PreH17 : (contain_all_correct_addrs m_node b )) (PreH18 : (not_key k l1 m_node )) (PreH19 : (bucket_cells_nonnull bucks_ph )) (PreH20 : (i <> 0)) (PreH21 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH22 : ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp)))) (PreH23 : (retval <> 0)),
  (PtrArray.full bucks_ph 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (h_val) (lh)) 0))
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
|--
  “ (retval = 1) ”
  &&  “ (k = k_cur) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m_node m1 ) ”
  &&  “ (l2 = ((@cons Z) (i_v) (l_tail))) ”
  &&  “ ((m_node (k_cur)) = ((@Some Z) (i_v))) ”
  &&  “ ((b (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (((@app Z) (l1) (l2))))))) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (l1) (l2))) (0)) = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (l1 <> (@nil Z)) ”
  &&  “ (l1 = ((@cons Z) (h_val) (t_l1))) ”
  &&  “ (h_val = ((@Znth Z) (ind) (lh) (0))) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (not_key k l1 m_node ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((m2 (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (vp))) ”
  &&  “ (retval <> 0) ”
  &&  (((bucks_ph + (ind * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i bucks_ph ind 0 211 ((@replace_Znth Z) (ind) (h_val) (lh)) )
  **  (store_string key k )
  **  (store_string kp k_cur )
  **  ((i) # Ptr  |-> p_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b ind )
  **  (sllbseg &(((RE_const (h_val) (FET_struct "blist"))) ->ₛ "next") i t_l1 )
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") )
  **  ((valid) # Int  |->_)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> kp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> vp)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (h_val) (lh)) 0))
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_cur )
  **  (sll p_next l_tail )
.

Definition hashtbl_find_which_implies_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (top_ph: Z)  (bucks_ph: Z)  (l: (@list Z))  (lh: (@list Z))  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (top_ph: Z)  (bucks_ph: Z)  (l: (@list Z))  (lh: (@list Z))  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m1 ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m_node b ) ”
  &&  “ (bucket_cells_nonnull bucks_ph ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  (dll top_ph 0 l )
  **  (PtrArray.full bucks_ph 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m_node )
).

(*----- Function hashtbl_findref -----*)

Definition hashtbl_findref_safety_wit_1 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b0 )) (PreH7 : (contain_all_correct_addrs m_node b0 )) (PreH8 : (bucket_cells_nonnull h_bucks )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
|--
  “ (211 <> 0) ”
.

Definition hashtbl_findref_safety_wit_2 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b0 )) (PreH7 : (contain_all_correct_addrs m_node b0 )) (PreH8 : (bucket_cells_nonnull h_bucks )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((( &( "i" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_findref_safety_wit_3 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH2 : (node_value_map m_node m )) (PreH3 : (contain_all_addrs m_node l )) (PreH4 : (repr_all_heads lh b0 )) (PreH5 : (contain_all_correct_addrs m_node b0 )) (PreH6 : (bucket_cells_nonnull h_bucks )) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (not_key k l_prev m_node )) (PreH12 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_findref_safety_wit_4 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval = 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ False ”
.

Definition hashtbl_findref_safety_wit_5 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval <> 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ False ”
.

Definition hashtbl_findref_safety_wit_6 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v = 0)) (PreH2 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH3 : (node_value_map m_node m )) (PreH4 : (contain_all_addrs m_node l )) (PreH5 : (repr_all_heads lh b0 )) (PreH6 : (contain_all_correct_addrs m_node b0 )) (PreH7 : (bucket_cells_nonnull h_bucks )) (PreH8 : (0 <= ind)) (PreH9 : (ind < 211)) (PreH10 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH11 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH12 : (not_key k l_prev m_node )) (PreH13 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_findref_entail_wit_1 :=
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b0 )) (PreH7 : (contain_all_correct_addrs m_node b0 )) (PreH8 : (bucket_cells_nonnull h_bucks )),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l_2: (@list Z))  (l0: (@list Z))  (l_prev: (@list Z))  (l_res: (@list Z))  (lh_2: (@list Z))  (top_2: Z)  (b0_2: (Z -> (@option (Z * (@list Z)))))  (h_bucks_2: Z)  (i_v: Z) ,
  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node_2 m ) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b0_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b0_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks_2 ) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((b0_2 ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node_2 ) ”
  &&  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  (sllbseg (h_bucks_2 + ((retval % ( 211 ) ) * sizeof(PTR))) (h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) l_prev )
  **  (((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0_2 (retval % ( 211 ) ) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dll top_2 0 l_2 )
  **  (PtrArray.missing_i h_bucks_2 (retval % ( 211 ) ) 0 211 lh_2 )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
) \/
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m_node m )) (PreH5 : (contain_all_addrs m_node l )) (PreH6 : (repr_all_heads lh b0 )) (PreH7 : (contain_all_correct_addrs m_node b0 )) (PreH8 : (bucket_cells_nonnull h_bucks )),
  (dll top 0 l )
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l_2: (@list Z))  (l_res: (@list Z))  (lh_2: (@list Z))  (b0_2: (Z -> (@option (Z * (@list Z)))))  (i_v: Z) ,
  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node_2 m ) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b0_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b0_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((b0_2 ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) ((retval % ( 211 ) )) (lh_2) (0))) (((@app Z) ((@nil Z)) (l_res))))))) ”
  &&  “ (not_key k (@nil Z) m_node_2 ) ”
  &&  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  (((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0_2 (retval % ( 211 ) ) )
  **  (dll top 0 l_2 )
  **  (PtrArray.missing_i h_bucks (retval % ( 211 ) ) 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
).

Definition hashtbl_findref_entail_wit_2_1 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval = 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (retval = 0) ”
  &&  “ (k <> k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_entail_wit_2_2 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval = 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (retval = 0) ”
  &&  “ (k <> k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_entail_wit_3_1 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval <> 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_entail_wit_3_2 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval <> 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_entail_wit_4 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval <> 0)),
  ((( &( "b" ) )) # Ptr  |-> i_v)
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (i_v = i_v) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((( &( "b" ) )) # Ptr  |-> i_v)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  ((i) # Ptr  |-> i_v)
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_entail_wit_5 :=
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval = 0)),
  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l_2: (@list Z))  (l0_2: (@list Z))  (l_prev_2: (@list Z))  (l_res_2: (@list Z))  (lh_2: (@list Z))  (top_2: Z)  (b0_2: (Z -> (@option (Z * (@list Z)))))  (h_bucks_2: Z)  (i_v_2: Z) ,
  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node_2 m ) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b0_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b0_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks_2 ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (l0_2))))) ”
  &&  “ (l0_2 = ((@app Z) (l_prev_2) (l_res_2))) ”
  &&  “ (not_key k l_prev_2 m_node_2 ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  (sllbseg (h_bucks_2 + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l_prev_2 )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_2)
  **  (sll i_v_2 l_res_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0_2 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dll top_2 0 l_2 )
  **  (PtrArray.missing_i h_bucks_2 ind 0 211 lh_2 )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
) \/
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_key: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list_current)) (PreH3 : (i_v <> 0)) (PreH4 : (i <> 0)) (PreH5 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH6 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH7 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH8 : (i_v <> 0)) (PreH9 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH10 : (node_value_map m_node m )) (PreH11 : (contain_all_addrs m_node l )) (PreH12 : (repr_all_heads lh b0 )) (PreH13 : (contain_all_correct_addrs m_node b0 )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (0 <= ind)) (PreH16 : (ind < 211)) (PreH17 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH18 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH19 : (not_key k l_prev m_node )) (PreH20 : (i <> 0)) (PreH21 : (retval = 0)),
  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  EX (m_node_2: ((@list Z) -> (@option Z)))  (l_2: (@list Z))  (l_prev_2: (@list Z))  (lh_2: (@list Z))  (b0_2: (Z -> (@option (Z * (@list Z))))) ,
  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node_2 m ) ”
  &&  “ (contain_all_addrs m_node_2 l_2 ) ”
  &&  “ (repr_all_heads lh_2 b0_2 ) ”
  &&  “ (contain_all_correct_addrs m_node_2 b0_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh_2) (0))) (((@app Z) (l_prev_2) (l_resres))))))) ”
  &&  “ (not_key k l_prev_2 m_node_2 ) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  (sllbseg (h_bucks + (ind * sizeof(PTR))) &(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") l_prev_2 )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0_2 ind )
  **  (dll top 0 l_2 )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m_node_2 )
).

Definition hashtbl_findref_return_wit_1 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v = 0)) (PreH2 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH3 : (node_value_map m_node m )) (PreH4 : (contain_all_addrs m_node l )) (PreH5 : (repr_all_heads lh b0 )) (PreH6 : (contain_all_correct_addrs m_node b0 )) (PreH7 : (bucket_cells_nonnull h_bucks )) (PreH8 : (0 <= ind)) (PreH9 : (ind < 211)) (PreH10 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH11 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH12 : (not_key k l_prev m_node )) (PreH13 : (i <> 0)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  (“ ((m (k)) = (@None Z)) ”
  &&  “ (0 = 0) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
  ||
  (EX (p: Z) ,
  “ ((m (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ (0 = &(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
.

Definition hashtbl_findref_return_wit_2 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z) (head: Z) (l_prevres: (@list Z))  (PreH1 : (i <> 0)) (PreH2 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH3 : (l_prev = ((@cons Z) (head) (l_prevres)))) (PreH4 : (ind <= UINT_MAX)) (PreH5 : (ind >= 0)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list_current)) (PreH8 : (i_v <> 0)) (PreH9 : (i <> 0)) (PreH10 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH11 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH12 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH13 : (i_v <> 0)) (PreH14 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH15 : (node_value_map m_node m )) (PreH16 : (contain_all_addrs m_node l )) (PreH17 : (repr_all_heads lh b0 )) (PreH18 : (contain_all_correct_addrs m_node b0 )) (PreH19 : (bucket_cells_nonnull h_bucks )) (PreH20 : (0 <= ind)) (PreH21 : (ind < 211)) (PreH22 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH23 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH24 : (not_key k l_prev m_node )) (PreH25 : (i <> 0)) (PreH26 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (head) (lh)))) )
  **  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (head) (lh)) 0))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  (“ ((m (k)) = (@None Z)) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") = 0) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
  ||
  (EX (p: Z) ,
  “ ((m (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") = &(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
.

Definition hashtbl_findref_return_wit_3 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (l_prev = (@nil Z))) (PreH2 : ((h_bucks + (ind * sizeof(PTR))) = i)) (PreH3 : (i <> 0)) (PreH4 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (ind <= UINT_MAX)) (PreH6 : (ind >= 0)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list_current)) (PreH9 : (i_v <> 0)) (PreH10 : (i <> 0)) (PreH11 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH12 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH13 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH14 : (i_v <> 0)) (PreH15 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH16 : (node_value_map m_node m )) (PreH17 : (contain_all_addrs m_node l )) (PreH18 : (repr_all_heads lh b0 )) (PreH19 : (contain_all_correct_addrs m_node b0 )) (PreH20 : (bucket_cells_nonnull h_bucks )) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (not_key k l_prev m_node )) (PreH26 : (i <> 0)) (PreH27 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (i_v) (((@replace_Znth Z) (ind) (i_v_next) (lh)))) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (i_v_next) (lh)) 0))
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  (“ ((m (k)) = (@None Z)) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") = 0) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
  ||
  (EX (p: Z) ,
  “ ((m (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "val") = &(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
.

Definition hashtbl_findref_partial_solve_wit_1 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) ,
  (store_hash_skeleton h m )
  **  (store_string key k )
|--
  (store_hash_skeleton h m )
  **  (store_string key k )
.

Definition hashtbl_findref_partial_solve_wit_2 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b0: (Z -> (@option (Z * (@list Z)))))  (PreH1 : (node_value_map m_node m )) (PreH2 : (contain_all_addrs m_node l )) (PreH3 : (repr_all_heads lh b0 )) (PreH4 : (contain_all_correct_addrs m_node b0 )) (PreH5 : (bucket_cells_nonnull h_bucks )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  (store_string key k )
|--
  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
.

Definition hashtbl_findref_partial_solve_wit_3_pure :=
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v <> 0)) (PreH2 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH3 : (node_value_map m_node m )) (PreH4 : (contain_all_addrs m_node l )) (PreH5 : (repr_all_heads lh b0 )) (PreH6 : (contain_all_correct_addrs m_node b0 )) (PreH7 : (bucket_cells_nonnull h_bucks )) (PreH8 : (0 <= ind)) (PreH9 : (ind < 211)) (PreH10 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH11 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH12 : (not_key k l_prev m_node )) (PreH13 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (k_list_current: (@list Z)) ,
  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
) \/
(
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (ind <= UINT_MAX)) (PreH2 : (ind >= 0)) (PreH3 : (i_v <> 0)) (PreH4 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH5 : (node_value_map m_node m )) (PreH6 : (contain_all_addrs m_node l )) (PreH7 : (repr_all_heads lh b0 )) (PreH8 : (contain_all_correct_addrs m_node b0 )) (PreH9 : (bucket_cells_nonnull h_bucks )) (PreH10 : (0 <= ind)) (PreH11 : (ind < 211)) (PreH12 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH13 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH14 : (not_key k l_prev m_node )) (PreH15 : (i <> 0)),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "i" ) )) # Ptr  |-> i)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (k_list_current: (@list Z)) ,
  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
).

Definition hashtbl_findref_partial_solve_wit_3_aux :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z)  (PreH1 : (i_v <> 0)) (PreH2 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH3 : (node_value_map m_node m )) (PreH4 : (contain_all_addrs m_node l )) (PreH5 : (repr_all_heads lh b0 )) (PreH6 : (contain_all_correct_addrs m_node b0 )) (PreH7 : (bucket_cells_nonnull h_bucks )) (PreH8 : (0 <= ind)) (PreH9 : (ind < 211)) (PreH10 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH11 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH12 : (not_key k l_prev m_node )) (PreH13 : (i <> 0)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((i) # Ptr  |-> i_v)
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
  **  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (k_list_current: (@list Z)) ,
  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  ((i) # Ptr  |-> i_v)
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  (sll i_v l_res )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
.

Definition hashtbl_findref_partial_solve_wit_3 := hashtbl_findref_partial_solve_wit_3_pure -> hashtbl_findref_partial_solve_wit_3_aux.

Definition hashtbl_findref_partial_solve_wit_4 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z)  (PreH1 : (i_v <> 0)) (PreH2 : (i <> 0)) (PreH3 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH4 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH5 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH6 : (i_v <> 0)) (PreH7 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH8 : (node_value_map m_node m )) (PreH9 : (contain_all_addrs m_node l )) (PreH10 : (repr_all_heads lh b0 )) (PreH11 : (contain_all_correct_addrs m_node b0 )) (PreH12 : (bucket_cells_nonnull h_bucks )) (PreH13 : (0 <= ind)) (PreH14 : (ind < 211)) (PreH15 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH16 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH17 : (not_key k l_prev m_node )) (PreH18 : (i <> 0)),
  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  (store_string i_v_key k_list_current )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (store_string key k )
|--
  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_partial_solve_wit_5 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (i_v = i_v)) (PreH2 : (ind <= UINT_MAX)) (PreH3 : (ind >= 0)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list_current)) (PreH6 : (i_v <> 0)) (PreH7 : (i <> 0)) (PreH8 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH9 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH10 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH11 : (i_v <> 0)) (PreH12 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH13 : (node_value_map m_node m )) (PreH14 : (contain_all_addrs m_node l )) (PreH15 : (repr_all_heads lh b0 )) (PreH16 : (contain_all_correct_addrs m_node b0 )) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (0 <= ind)) (PreH19 : (ind < 211)) (PreH20 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH21 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH22 : (not_key k l_prev m_node )) (PreH23 : (i <> 0)) (PreH24 : (retval <> 0)),
  ((i) # Ptr  |-> i_v_next)
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
|--
  “ (i_v_next = i_v_next) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
.

Definition hashtbl_findref_partial_solve_wit_6 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (l_prev = (@nil Z))) (PreH2 : ((h_bucks + (ind * sizeof(PTR))) = i)) (PreH3 : (i <> 0)) (PreH4 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (ind <= UINT_MAX)) (PreH6 : (ind >= 0)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list_current)) (PreH9 : (i_v <> 0)) (PreH10 : (i <> 0)) (PreH11 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH12 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH13 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH14 : (i_v <> 0)) (PreH15 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH16 : (node_value_map m_node m )) (PreH17 : (contain_all_addrs m_node l )) (PreH18 : (repr_all_heads lh b0 )) (PreH19 : (contain_all_correct_addrs m_node b0 )) (PreH20 : (bucket_cells_nonnull h_bucks )) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (not_key k l_prev m_node )) (PreH26 : (i <> 0)) (PreH27 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (i_v_next) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  “ (l_prev = (@nil Z)) ”
  &&  “ ((h_bucks + (ind * sizeof(PTR))) = i) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (i_v_next) (lh)) 0))
  **  (PtrArray.missing_i h_bucks ind 0 211 ((@replace_Znth Z) (ind) (i_v_next) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
.

Definition hashtbl_findref_partial_solve_wit_7 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z) (head: Z) (l_prevres: (@list Z))  (PreH1 : (i_v_next = i_v_next)) (PreH2 : (i <> 0)) (PreH3 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH4 : (l_prev = ((@cons Z) (head) (l_prevres)))) (PreH5 : (ind <= UINT_MAX)) (PreH6 : (ind >= 0)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list_current)) (PreH9 : (i_v <> 0)) (PreH10 : (i <> 0)) (PreH11 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH12 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH13 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH14 : (i_v <> 0)) (PreH15 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH16 : (node_value_map m_node m )) (PreH17 : (contain_all_addrs m_node l )) (PreH18 : (repr_all_heads lh b0 )) (PreH19 : (contain_all_correct_addrs m_node b0 )) (PreH20 : (bucket_cells_nonnull h_bucks )) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (not_key k l_prev m_node )) (PreH26 : (i <> 0)) (PreH27 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (head) (lh)) )
  **  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (l_prev = ((@cons Z) (head) (l_prevres))) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (head) (lh)) 0))
  **  (PtrArray.missing_i h_bucks ind 0 211 ((@replace_Znth Z) (ind) (head) (lh)) )
  **  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
.

Definition hashtbl_findref_partial_solve_wit_8 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z) (head: Z) (l_prevres: (@list Z))  (PreH1 : (i <> 0)) (PreH2 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH3 : (l_prev = ((@cons Z) (head) (l_prevres)))) (PreH4 : (ind <= UINT_MAX)) (PreH5 : (ind >= 0)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list_current)) (PreH8 : (i_v <> 0)) (PreH9 : (i <> 0)) (PreH10 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH11 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH12 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH13 : (i_v <> 0)) (PreH14 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH15 : (node_value_map m_node m )) (PreH16 : (contain_all_addrs m_node l )) (PreH17 : (repr_all_heads lh b0 )) (PreH18 : (contain_all_correct_addrs m_node b0 )) (PreH19 : (bucket_cells_nonnull h_bucks )) (PreH20 : (0 <= ind)) (PreH21 : (ind < 211)) (PreH22 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH23 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH24 : (not_key k l_prev m_node )) (PreH25 : (i <> 0)) (PreH26 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (head) (lh)) )
  **  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (head) (lh)) 0))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (l_prev = ((@cons Z) (head) (l_prevres))) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i h_bucks ind 0 211 ((@replace_Znth Z) (ind) (head) (lh)) )
  **  ((i) # Ptr  |-> i_v_next)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (head) (lh)) 0))
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres )
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
.

Definition hashtbl_findref_partial_solve_wit_9 :=
forall (m: ((@list Z) -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (m_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (l0: (@list Z)) (l_prev: (@list Z)) (l_res: (@list Z)) (lh: (@list Z)) (top: Z) (b0: (Z -> (@option (Z * (@list Z))))) (ind: Z) (h_bucks: Z) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (l_resres: (@list Z)) (i_v_next: Z) (i_v_key: Z) (retval: Z)  (PreH1 : (l_prev = (@nil Z))) (PreH2 : ((h_bucks + (ind * sizeof(PTR))) = i)) (PreH3 : (i <> 0)) (PreH4 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH5 : (ind <= UINT_MAX)) (PreH6 : (ind >= 0)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list_current)) (PreH9 : (i_v <> 0)) (PreH10 : (i <> 0)) (PreH11 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))) (PreH12 : (l_res = ((@cons Z) (i_v) (l_resres)))) (PreH13 : (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH14 : (i_v <> 0)) (PreH15 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH16 : (node_value_map m_node m )) (PreH17 : (contain_all_addrs m_node l )) (PreH18 : (repr_all_heads lh b0 )) (PreH19 : (contain_all_correct_addrs m_node b0 )) (PreH20 : (bucket_cells_nonnull h_bucks )) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (not_key k l_prev m_node )) (PreH26 : (i <> 0)) (PreH27 : (retval <> 0)),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (ind) (i_v_next) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (i_v_next) (lh)) 0))
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
|--
  “ (l_prev = (@nil Z)) ”
  &&  “ ((h_bucks + (ind * sizeof(PTR))) = i) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (ind <= UINT_MAX) ”
  &&  “ (ind >= 0) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list_current) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (i_v <> 0) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((b0 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (((@Znth Z) (ind) (lh) (0))) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (not_key k l_prev m_node ) ”
  &&  “ (i <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i h_bucks ind 0 211 ((@replace_Znth Z) (ind) (i_v_next) (lh)) )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> (Znth ind ((@replace_Znth Z) (ind) (i_v_next) (lh)) 0))
  **  (store_string key k )
  **  (store_string i_v_key k_list_current )
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll b0 ind )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
.

Definition hashtbl_findref_which_implies_wit_1 :=
(
forall (m: ((@list Z) -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (l: (@list Z))  (lh: (@list Z))  (h_bucks: Z)  (top: Z)  (b0: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
) \/
(
forall (m: ((@list Z) -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m )
|--
  EX (m_node: ((@list Z) -> (@option Z)))  (l: (@list Z))  (lh: (@list Z))  (h_bucks: Z)  (top: Z)  (b0: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m_node m ) ”
  &&  “ (contain_all_addrs m_node l ) ”
  &&  “ (repr_all_heads lh b0 ) ”
  &&  “ (contain_all_correct_addrs m_node b0 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b0 )
  **  ((@store_map (@list Z) Z) store_name m_node )
).

Definition hashtbl_findref_which_implies_wit_2 :=
(
forall (m: ((@list Z) -> (@option Z))) (m_node: ((@list Z) -> (@option Z))) (l_res: (@list Z)) (l_prev: (@list Z)) (i: Z) (i_v: Z) (ind: Z) (h: Z) (h_bucks: Z) (k_list_current: (@list Z))  (PreH1 : (i_v <> 0)) (PreH2 : (i <> 0)) (PreH3 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))),
  ((i) # Ptr  |-> i_v)
  **  ((@store_map (@list Z) Z) store_name m_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  (sll i_v l_res )
|--
  EX (k_list_current_2: (@list Z))  (l_resres: (@list Z))  (i_v_next: Z)  (i_v_key: Z) ,
  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current_2)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l_resres))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> i_v_next)
  **  (sll i_v_next l_resres )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  (store_string i_v_key k_list_current_2 )
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current_2 )
) \/
(
forall (m: ((@list Z) -> (@option Z))) (m_node: ((@list Z) -> (@option Z))) (l_res: (@list Z)) (i: Z) (i_v: Z) (k_list_current: (@list Z)) (x: Z) (l0: (@list Z))  (PreH1 : (i_v = x)) (PreH2 : (l_res = ((@cons Z) (x) (l0)))) (PreH3 : (i_v = x)) (PreH4 : (i_v <> 0)) (PreH5 : (i <> 0)) (PreH6 : ((m_node (k_list_current)) = ((@Some Z) (i_v)))),
  ((@store_map (@list Z) Z) store_name m_node )
|--
  EX (k_list_current_2: (@list Z))  (i_v_key: Z) ,
  “ (valid_string k_list_current_2 ) ”
  &&  “ (i_v <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ ((m_node (k_list_current_2)) = ((@Some Z) (i_v))) ”
  &&  “ (l_res = ((@cons Z) (i_v) (l0))) ”
  &&  “ (&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  (CharArray.full i_v_key ((string_length (k_list_current_2)) + 1 ) (c_string (k_list_current_2)) )
  **  ((&(((RE_const (i_v) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> i_v_key)
  **  ((@store_map_missing_i (@list Z) Z) store_name m_node k_list_current_2 )
).

Definition hashtbl_findref_which_implies_wit_3 :=
forall (m: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (i: Z) (i_v: Z) (b: Z) (b_next: Z) (ind: Z) (h: Z) (h_bucks: Z)  (PreH1 : (i_v = b_next)) (PreH2 : (i <> 0)) (PreH3 : (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next") <> 0)),
  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) i l_prev )
|--
  (“ (l_prev = (@nil Z)) ”
  &&  “ ((h_bucks + (ind * sizeof(PTR))) = i) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |-> b_next))
  ||
  (EX (head: Z)  (l_prevres: (@list Z)) ,
  “ (i_v = b_next) ”
  &&  “ (i <> 0) ”
  &&  “ (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (l_prev = ((@cons Z) (head) (l_prevres))) ”
  &&  ((i) # Ptr  |-> i_v)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (((h_bucks + (ind * sizeof(PTR)))) # Ptr  |-> head)
  **  (sllbseg &(((RE_const (head) (FET_struct "blist"))) ->ₛ "next") i l_prevres ))
.

(*----- Function hashtbl_remove -----*)

Definition hashtbl_remove_safety_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_addrs m1_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m1_node b )) (PreH8 : (bucket_cells_nonnull h_bucks )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((( &( "it" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((@store_map Z Z) store_uint m2 )
  **  ((removed) # Int  |->_)
|--
  “ (211 <> 0) ”
.

Definition hashtbl_remove_safety_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_addrs m1_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m1_node b )) (PreH8 : (bucket_cells_nonnull h_bucks )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((( &( "it" ) )) # Ptr  |->_)
  **  ((( &( "ind" ) )) # UInt  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((@store_map Z Z) store_uint m2 )
  **  ((removed) # Int  |->_)
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_remove_safety_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (map_composable m1 m2 )) (PreH2 : (node_value_map m1_node m1 )) (PreH3 : (not_key k l_prev m1_node )) (PreH4 : ((@NoDup Z) l_res )) (PreH5 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH6 : (0 <= ind)) (PreH7 : (ind < 211)) (PreH8 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH9 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH10 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH11 : (repr_all_heads lh bucket_map )) (PreH12 : (contain_all_correct_addrs m1_node bucket_map )) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (it <> 0)) (PreH15 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH16 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH17 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval = 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ False ”
.

Definition hashtbl_remove_safety_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ False ”
.

Definition hashtbl_remove_safety_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (top <> itv)) (PreH2 : (retval = 1)) (PreH3 : (k = k_list)) (PreH4 : (itv <> 0)) (PreH5 : (it <> 0)) (PreH6 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH7 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH8 : (map_composable m1 m2 )) (PreH9 : (node_value_map m1_node m1 )) (PreH10 : (not_key k l_prev m1_node )) (PreH11 : ((@NoDup Z) l_res )) (PreH12 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH13 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH16 : (itv <> 0)) (PreH17 : (map_composable m1 m2 )) (PreH18 : (node_value_map m1_node m1 )) (PreH19 : (not_key k l_prev m1_node )) (PreH20 : ((@NoDup Z) l_res )) (PreH21 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH22 : (0 <= ind)) (PreH23 : (ind < 211)) (PreH24 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH25 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH26 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH27 : (repr_all_heads lh bucket_map )) (PreH28 : (contain_all_correct_addrs m1_node bucket_map )) (PreH29 : (bucket_cells_nonnull h_bucks )) (PreH30 : (it <> 0)) (PreH31 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH32 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH33 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH34 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (top = itv)) (PreH2 : (retval = 1)) (PreH3 : (k = k_list)) (PreH4 : (itv <> 0)) (PreH5 : (it <> 0)) (PreH6 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH7 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH8 : (map_composable m1 m2 )) (PreH9 : (node_value_map m1_node m1 )) (PreH10 : (not_key k l_prev m1_node )) (PreH11 : ((@NoDup Z) l_res )) (PreH12 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH13 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH16 : (itv <> 0)) (PreH17 : (map_composable m1 m2 )) (PreH18 : (node_value_map m1_node m1 )) (PreH19 : (not_key k l_prev m1_node )) (PreH20 : ((@NoDup Z) l_res )) (PreH21 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH22 : (0 <= ind)) (PreH23 : (ind < 211)) (PreH24 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH25 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH26 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH27 : (repr_all_heads lh bucket_map )) (PreH28 : (contain_all_correct_addrs m1_node bucket_map )) (PreH29 : (bucket_cells_nonnull h_bucks )) (PreH30 : (it <> 0)) (PreH31 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH32 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH33 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH34 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (dl_prev <> 0)) (PreH2 : (top = itv)) (PreH3 : (retval = 1)) (PreH4 : (k = k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ False ”
.

Definition hashtbl_remove_safety_wit_9 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (dl_prev = 0)) (PreH2 : (top = itv)) (PreH3 : (retval = 1)) (PreH4 : (k = k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_10 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (dl_prev = 0)) (PreH2 : (top <> itv)) (PreH3 : (retval = 1)) (PreH4 : (k = k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_11 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z)  (PreH1 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH2 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH3 : (dl_prev <> 0)) (PreH4 : (top <> itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_12 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH4 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH5 : (dl_prev <> 0)) (PreH6 : (top <> itv)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list)) (PreH9 : (itv <> 0)) (PreH10 : (it <> 0)) (PreH11 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH12 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH13 : (map_composable m1 m2 )) (PreH14 : (node_value_map m1_node m1 )) (PreH15 : (not_key k l_prev m1_node )) (PreH16 : ((@NoDup Z) l_res )) (PreH17 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH18 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH19 : (bucket_cells_nonnull h_bucks )) (PreH20 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : (itv <> 0)) (PreH22 : (map_composable m1 m2 )) (PreH23 : (node_value_map m1_node m1 )) (PreH24 : (not_key k l_prev m1_node )) (PreH25 : ((@NoDup Z) l_res )) (PreH26 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH27 : (0 <= ind)) (PreH28 : (ind < 211)) (PreH29 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH30 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH31 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH32 : (repr_all_heads lh bucket_map )) (PreH33 : (contain_all_correct_addrs m1_node bucket_map )) (PreH34 : (bucket_cells_nonnull h_bucks )) (PreH35 : (it <> 0)) (PreH36 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH37 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH38 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH39 : (retval <> 0)),
  ((( &( "res" ) )) # UInt  |-> val)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_13 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (z: Z) (l0_2: (@list Z)) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH3 : (b_down <> 0)) (PreH4 : (dl_prev = 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  ((( &( "res" ) )) # UInt  |-> val)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_14 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (dl_prev = 0)) (PreH4 : (top = itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  ((( &( "res" ) )) # UInt  |-> val)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_15 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down = 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top = itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  ((( &( "res" ) )) # UInt  |-> val)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_16 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (z: Z) (l0_2: (@list Z))  (PreH1 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH2 : (b_down = 0)) (PreH3 : (dl_prev = 0)) (PreH4 : (top <> itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  ((( &( "res" ) )) # UInt  |-> val)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_17 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z)  (PreH1 : (b_down = 0)) (PreH2 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH3 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH4 : (dl_prev <> 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  ((( &( "res" ) )) # UInt  |-> val)
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_remove_safety_wit_18 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (itv = 0)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (not_key k l_prev m1_node )) (PreH5 : ((@NoDup Z) l_res )) (PreH6 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH12 : (repr_all_heads lh bucket_map )) (PreH13 : (contain_all_correct_addrs m1_node bucket_map )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (it <> 0)) (PreH16 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH17 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH18 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_safety_wit_19 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (itv = 0)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (not_key k l_prev m1_node )) (PreH5 : ((@NoDup Z) l_res )) (PreH6 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH12 : (repr_all_heads lh bucket_map )) (PreH13 : (contain_all_correct_addrs m1_node bucket_map )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (it <> 0)) (PreH16 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH17 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH18 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_remove_entail_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_addrs m1_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m1_node b )) (PreH8 : (bucket_cells_nonnull h_bucks )) (PreH9 : (map_composable m1 m2 )),
  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((removed) # Int  |->_)
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (l_prev: (@list Z))  (l_res: (@list Z))  (l0: (@list Z))  (buck: Z)  (dl_up: (@list Z))  (dl_down: (@list Z))  (dl_prev: Z)  (lh_2: (@list Z))  (bucket_map: (Z -> (@option (Z * (@list Z)))))  (itv: Z)  (top_2: Z)  (h_bucks_2: Z) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (not_key k l_prev m1_node_2 ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((bucket_map ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node_2 ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh_2 bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks_2 ) ”
  &&  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top_2 = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top_2 <> 0)) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  (((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map (retval % ( 211 ) ) )
  **  (sllbseg (h_bucks_2 + ((retval % ( 211 ) ) * sizeof(PTR))) (h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks_2 (retval % ( 211 ) ) 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m1_node_2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dllseg top_2 itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b: (Z -> (@option (Z * (@list Z))))) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (retval = (hash_string_k (k)))) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_addrs m1_node l )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (contain_all_correct_addrs m1_node b )) (PreH8 : (bucket_cells_nonnull h_bucks )) (PreH9 : (map_composable m1 m2 )),
  (dll top 0 l )
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (l_res: (@list Z))  (buck: Z)  (dl_up: (@list Z))  (dl_down: (@list Z))  (dl_prev: Z)  (lh_2: (@list Z))  (bucket_map: (Z -> (@option (Z * (@list Z)))))  (itv: Z) ,
  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (not_key k (@nil Z) m1_node_2 ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((retval % ( 211 ) ) = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= (retval % ( 211 ) )) ”
  &&  “ ((retval % ( 211 ) ) < 211) ”
  &&  “ ((bucket_map ((retval % ( 211 ) ))) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (((@app Z) ((@nil Z)) (l_res))))))) ”
  &&  “ (contain_all_addrs m1_node_2 ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh_2 bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ ((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR))) <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  (((h_bucks + ((retval % ( 211 ) ) * sizeof(PTR)))) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map (retval % ( 211 ) ) )
  **  (sll itv l_res )
  **  (PtrArray.missing_i h_bucks (retval % ( 211 ) ) 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m1_node_2 )
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_remove_entail_wit_2_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval = 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (retval = 0) ”
  &&  “ (k <> k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_entail_wit_2_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval = 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (retval = 0) ”
  &&  “ (k <> k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval = 0) ”
  &&  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_entail_wit_3_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_entail_wit_3_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (k = k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_entail_wit_4 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (k <> k_list)) (PreH3 : (itv <> 0)) (PreH4 : (it <> 0)) (PreH5 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH6 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH7 : (map_composable m1 m2 )) (PreH8 : (node_value_map m1_node m1 )) (PreH9 : (not_key k l_prev m1_node )) (PreH10 : ((@NoDup Z) l_res )) (PreH11 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH12 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH13 : (bucket_cells_nonnull h_bucks )) (PreH14 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH15 : (itv <> 0)) (PreH16 : (map_composable m1 m2 )) (PreH17 : (node_value_map m1_node m1 )) (PreH18 : (not_key k l_prev m1_node )) (PreH19 : ((@NoDup Z) l_res )) (PreH20 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH21 : (0 <= ind)) (PreH22 : (ind < 211)) (PreH23 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH24 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH25 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH26 : (repr_all_heads lh bucket_map )) (PreH27 : (contain_all_correct_addrs m1_node bucket_map )) (PreH28 : (bucket_cells_nonnull h_bucks )) (PreH29 : (it <> 0)) (PreH30 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH31 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH32 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH33 : (retval = 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (l_prev_2: (@list Z))  (l_res_2: (@list Z))  (l0_2: (@list Z))  (buck_2: Z)  (dl_up_2: (@list Z))  (dl_down_2: (@list Z))  (dl_prev_2: Z)  (lh_2: (@list Z))  (bucket_map_2: (Z -> (@option (Z * (@list Z)))))  (itv_2: Z)  (top_2: Z)  (h_bucks_2: Z) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (not_key k l_prev_2 m1_node_2 ) ”
  &&  “ ((@NoDup Z) l_res_2 ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck_2) (l0_2))))) ”
  &&  “ (l0_2 = ((@app Z) (l_prev_2) (l_res_2))) ”
  &&  “ (contain_all_addrs m1_node_2 ((@app Z) (dl_up_2) (dl_down_2)) ) ”
  &&  “ (repr_all_heads lh_2 bucket_map_2 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 bucket_map_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks_2 ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((itv_2 = 0) -> ((l_res_2 = (@nil Z)) /\ (dl_down_2 = (@nil Z)))) ”
  &&  “ ((top_2 = itv_2) -> ((dl_prev_2 = 0) /\ (dl_up_2 = (@nil Z)))) ”
  &&  “ ((dl_up_2 <> (@nil Z)) -> (top_2 <> 0)) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> itv_2)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map_2 ind )
  **  (sllbseg (h_bucks_2 + (ind * sizeof(PTR))) &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") l_prev_2 )
  **  (sll itv_2 l_res_2 )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks_2 ind 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m1_node_2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dllseg top_2 itv_2 0 dl_prev_2 dl_up_2 )
  **  (dll itv_2 dl_prev_2 dl_down_2 )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (val <= UINT_MAX)) (PreH2 : (val >= 0)) (PreH3 : (retval = 0)) (PreH4 : (k <> k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval = 0)),
  (store_string b_key k_list )
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  (dllseg top itv 0 dl_prev dl_up )
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (l_prev_2: (@list Z))  (buck_2: Z)  (dl_up_2: (@list Z))  (dl_down_2: (@list Z))  (dl_prev_2: Z)  (lh_2: (@list Z))  (bucket_map_2: (Z -> (@option (Z * (@list Z))))) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (not_key k l_prev_2 m1_node_2 ) ”
  &&  “ ((@NoDup Z) l_resres ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map_2 (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck_2) (((@app Z) (l_prev_2) (l_resres))))))) ”
  &&  “ (contain_all_addrs m1_node_2 ((@app Z) (dl_up_2) (dl_down_2)) ) ”
  &&  “ (repr_all_heads lh_2 bucket_map_2 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 bucket_map_2 ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ ((b_next = 0) -> ((l_resres = (@nil Z)) /\ (dl_down_2 = (@nil Z)))) ”
  &&  “ ((top = b_next) -> ((dl_prev_2 = 0) /\ (dl_up_2 = (@nil Z)))) ”
  &&  “ ((dl_up_2 <> (@nil Z)) -> (top <> 0)) ”
  &&  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map_2 ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") l_prev_2 )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh_2 )
  **  ((@store_map (@list Z) Z) store_name m1_node_2 )
  **  (dllseg top b_next 0 dl_prev_2 dl_up_2 )
  **  (dll b_next dl_prev_2 dl_down_2 )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_remove_return_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (itv = 0)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (not_key k l_prev m1_node )) (PreH5 : ((@NoDup Z) l_res )) (PreH6 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH12 : (repr_all_heads lh bucket_map )) (PreH13 : (contain_all_correct_addrs m1_node bucket_map )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (it <> 0)) (PreH16 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH17 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH18 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 )
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (0 = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (0 = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH4 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH5 : (dl_prev <> 0)) (PreH6 : (top <> itv)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list)) (PreH9 : (itv <> 0)) (PreH10 : (it <> 0)) (PreH11 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH12 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH13 : (map_composable m1 m2 )) (PreH14 : (node_value_map m1_node m1 )) (PreH15 : (not_key k l_prev m1_node )) (PreH16 : ((@NoDup Z) l_res )) (PreH17 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH18 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH19 : (bucket_cells_nonnull h_bucks )) (PreH20 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : (itv <> 0)) (PreH22 : (map_composable m1 m2 )) (PreH23 : (node_value_map m1_node m1 )) (PreH24 : (not_key k l_prev m1_node )) (PreH25 : ((@NoDup Z) l_res )) (PreH26 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH27 : (0 <= ind)) (PreH28 : (ind < 211)) (PreH29 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH30 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH31 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH32 : (repr_all_heads lh bucket_map )) (PreH33 : (contain_all_correct_addrs m1_node bucket_map )) (PreH34 : (bucket_cells_nonnull h_bucks )) (PreH35 : (it <> 0)) (PreH36 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH37 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH38 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH39 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (z: Z) (l0_2: (@list Z)) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH3 : (b_down <> 0)) (PreH4 : (dl_prev = 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (dl_prev = 0)) (PreH4 : (top = itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down = 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top = itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (z: Z) (l0_2: (@list Z))  (PreH1 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH2 : (b_down = 0)) (PreH3 : (dl_prev = 0)) (PreH4 : (top <> itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_return_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z)  (PreH1 : (b_down = 0)) (PreH2 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH3 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH4 : (dl_prev <> 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |-> 1)
|--
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (val = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  ||
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (val = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))
.

Definition hashtbl_remove_partial_solve_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z)  (PreH1 : (map_composable m1 m2 )),
  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((removed) # Int  |->_)
|--
  “ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (lh: (@list Z)) (h_bucks: Z) (top: Z) (b: (Z -> (@option (Z * (@list Z)))))  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (contain_all_addrs m1_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (bucket_cells_nonnull h_bucks )) (PreH6 : (map_composable m1 m2 )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((removed) # Int  |->_)
|--
  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_addrs m1_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  (store_string key k )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_3_pure :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (itv <> 0)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (not_key k l_prev m1_node )) (PreH5 : ((@NoDup Z) l_res )) (PreH6 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH12 : (repr_all_heads lh bucket_map )) (PreH13 : (contain_all_correct_addrs m1_node bucket_map )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (it <> 0)) (PreH16 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH17 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH18 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (current_bucket_suffix m1_node bucket_map ind l_prev l_res ) ”
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (ind <= UINT_MAX)) (PreH2 : (ind >= 0)) (PreH3 : (itv <> 0)) (PreH4 : (map_composable m1 m2 )) (PreH5 : (node_value_map m1_node m1 )) (PreH6 : (not_key k l_prev m1_node )) (PreH7 : ((@NoDup Z) l_res )) (PreH8 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH9 : (0 <= ind)) (PreH10 : (ind < 211)) (PreH11 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH12 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH13 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH14 : (repr_all_heads lh bucket_map )) (PreH15 : (contain_all_correct_addrs m1_node bucket_map )) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (it <> 0)) (PreH18 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH19 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH20 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (current_bucket_suffix m1_node bucket_map ind l_prev l_res ) ”
).

Definition hashtbl_remove_partial_solve_wit_3_pure_split_goal_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (ind <= UINT_MAX)) (PreH2 : (ind >= 0)) (PreH3 : (itv <> 0)) (PreH4 : (map_composable m1 m2 )) (PreH5 : (node_value_map m1_node m1 )) (PreH6 : (not_key k l_prev m1_node )) (PreH7 : ((@NoDup Z) l_res )) (PreH8 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH9 : (0 <= ind)) (PreH10 : (ind < 211)) (PreH11 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH12 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH13 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH14 : (repr_all_heads lh bucket_map )) (PreH15 : (contain_all_correct_addrs m1_node bucket_map )) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (it <> 0)) (PreH18 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH19 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH20 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((( &( "b" ) )) # Ptr  |-> itv)
  **  ((( &( "ind" ) )) # UInt  |-> ind)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  ((( &( "it" ) )) # Ptr  |-> it)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (current_bucket_suffix m1_node bucket_map ind l_prev l_res ) ”
.

Definition hashtbl_remove_partial_solve_wit_3_aux :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z)  (PreH1 : (itv <> 0)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (not_key k l_prev m1_node )) (PreH5 : ((@NoDup Z) l_res )) (PreH6 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH7 : (0 <= ind)) (PreH8 : (ind < 211)) (PreH9 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH10 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH11 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH12 : (repr_all_heads lh bucket_map )) (PreH13 : (contain_all_correct_addrs m1_node bucket_map )) (PreH14 : (bucket_cells_nonnull h_bucks )) (PreH15 : (it <> 0)) (PreH16 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH17 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH18 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  (dll itv dl_prev dl_down )
  **  ((removed) # Int  |->_)
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (current_bucket_suffix m1_node bucket_map ind l_prev l_res ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  (dll itv dl_prev dl_down )
  **  ((@store_map Z Z) store_uint m2 )
  **  (sll itv l_res )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_3 := hashtbl_remove_partial_solve_wit_3_pure -> hashtbl_remove_partial_solve_wit_3_aux.

Definition hashtbl_remove_partial_solve_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z)  (PreH1 : (itv <> 0)) (PreH2 : (it <> 0)) (PreH3 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH4 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH5 : (map_composable m1 m2 )) (PreH6 : (node_value_map m1_node m1 )) (PreH7 : (not_key k l_prev m1_node )) (PreH8 : ((@NoDup Z) l_res )) (PreH9 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH10 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH11 : (bucket_cells_nonnull h_bucks )) (PreH12 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH13 : (itv <> 0)) (PreH14 : (map_composable m1 m2 )) (PreH15 : (node_value_map m1_node m1 )) (PreH16 : (not_key k l_prev m1_node )) (PreH17 : ((@NoDup Z) l_res )) (PreH18 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH19 : (0 <= ind)) (PreH20 : (ind < 211)) (PreH21 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH22 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH23 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH24 : (repr_all_heads lh bucket_map )) (PreH25 : (contain_all_correct_addrs m1_node bucket_map )) (PreH26 : (bucket_cells_nonnull h_bucks )) (PreH27 : (it <> 0)) (PreH28 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH29 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH30 : ((dl_up <> (@nil Z)) -> (top <> 0))),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  (store_string b_key k_list )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (store_string key k )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_5_pure :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (dl_prev <> 0)) (PreH2 : (top <> itv)) (PreH3 : (retval = 1)) (PreH4 : (k = k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  EX (z: Z)  (l0_2: (@list Z)) ,
  “ (dl_prev <> 0) ”
  &&  “ (top <> 0) ”
  &&  “ (((@cons Z) (top) (l0_2)) = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_prev <> 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dllseg z itv top dl_prev l0_2 )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (retval: Z) (l0_2: (@list Z))  (PreH1 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH2 : (dl_prev <> 0)) (PreH3 : (top <> itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  TT && emp 
|--
  “ (top <> 0) ”
  &&  emp
).

Definition hashtbl_remove_partial_solve_wit_5_pure_split_goal_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (retval: Z) (l0_2: (@list Z))  (PreH1 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH2 : (dl_prev <> 0)) (PreH3 : (top <> itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (top <> 0)
.

Definition hashtbl_remove_partial_solve_wit_5_aux :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (dl_prev <> 0)) (PreH2 : (top <> itv)) (PreH3 : (retval = 1)) (PreH4 : (k = k_list)) (PreH5 : (itv <> 0)) (PreH6 : (it <> 0)) (PreH7 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH8 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH9 : (map_composable m1 m2 )) (PreH10 : (node_value_map m1_node m1 )) (PreH11 : (not_key k l_prev m1_node )) (PreH12 : ((@NoDup Z) l_res )) (PreH13 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH14 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH15 : (bucket_cells_nonnull h_bucks )) (PreH16 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH17 : (itv <> 0)) (PreH18 : (map_composable m1 m2 )) (PreH19 : (node_value_map m1_node m1 )) (PreH20 : (not_key k l_prev m1_node )) (PreH21 : ((@NoDup Z) l_res )) (PreH22 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH23 : (0 <= ind)) (PreH24 : (ind < 211)) (PreH25 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH26 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH27 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH28 : (repr_all_heads lh bucket_map )) (PreH29 : (contain_all_correct_addrs m1_node bucket_map )) (PreH30 : (bucket_cells_nonnull h_bucks )) (PreH31 : (it <> 0)) (PreH32 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH33 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH34 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH35 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  EX (z: Z)  (l0_2: (@list Z)) ,
  “ (dl_prev <> 0) ”
  &&  “ (top <> 0) ”
  &&  “ (((@cons Z) (top) (l0_2)) = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_prev <> 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dllseg z itv top dl_prev l0_2 )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_5 := hashtbl_remove_partial_solve_wit_5_pure -> hashtbl_remove_partial_solve_wit_5_aux.

Definition hashtbl_remove_partial_solve_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z)  (PreH1 : (b_down <> 0)) (PreH2 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH3 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH4 : (dl_prev <> 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (b_down <> 0) ”
  &&  “ (b_down <> 0) ”
  &&  “ (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z)))))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_prev <> 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  (dll b_down itv dl_downres )
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down <> 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top <> itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  EX (z: Z)  (l0_2: (@list Z)) ,
  “ (b_down <> 0) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (b_down <> 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  (dll b_down itv dl_downres )
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down <> 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top = itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (b_down <> 0) ”
  &&  “ (b_down <> 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top = itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  (dll b_down itv dl_downres )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> itv)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_9 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH4 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH5 : (dl_prev <> 0)) (PreH6 : (top <> itv)) (PreH7 : (retval = 1)) (PreH8 : (k = k_list)) (PreH9 : (itv <> 0)) (PreH10 : (it <> 0)) (PreH11 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH12 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH13 : (map_composable m1 m2 )) (PreH14 : (node_value_map m1_node m1 )) (PreH15 : (not_key k l_prev m1_node )) (PreH16 : ((@NoDup Z) l_res )) (PreH17 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH18 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH19 : (bucket_cells_nonnull h_bucks )) (PreH20 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH21 : (itv <> 0)) (PreH22 : (map_composable m1 m2 )) (PreH23 : (node_value_map m1_node m1 )) (PreH24 : (not_key k l_prev m1_node )) (PreH25 : ((@NoDup Z) l_res )) (PreH26 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH27 : (0 <= ind)) (PreH28 : (ind < 211)) (PreH29 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH30 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH31 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH32 : (repr_all_heads lh bucket_map )) (PreH33 : (contain_all_correct_addrs m1_node bucket_map )) (PreH34 : (bucket_cells_nonnull h_bucks )) (PreH35 : (it <> 0)) (PreH36 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH37 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH38 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH39 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (dl_downres = ((@cons Z) (b_down) (dl_down_tail))) ”
  &&  “ (b_down <> 0) ”
  &&  “ (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z)))))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_prev <> 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_10 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (z: Z) (l0_2: (@list Z)) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH3 : (b_down <> 0)) (PreH4 : (dl_prev = 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (dl_downres = ((@cons Z) (b_down) (dl_down_tail))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (b_down <> 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_11 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (b_down_down: Z) (dl_down_tail: (@list Z))  (PreH1 : (dl_downres = ((@cons Z) (b_down) (dl_down_tail)))) (PreH2 : (b_down <> 0)) (PreH3 : (dl_prev = 0)) (PreH4 : (top = itv)) (PreH5 : (retval = 1)) (PreH6 : (k = k_list)) (PreH7 : (itv <> 0)) (PreH8 : (it <> 0)) (PreH9 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH10 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH11 : (map_composable m1 m2 )) (PreH12 : (node_value_map m1_node m1 )) (PreH13 : (not_key k l_prev m1_node )) (PreH14 : ((@NoDup Z) l_res )) (PreH15 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH16 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH17 : (bucket_cells_nonnull h_bucks )) (PreH18 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH19 : (itv <> 0)) (PreH20 : (map_composable m1 m2 )) (PreH21 : (node_value_map m1_node m1 )) (PreH22 : (not_key k l_prev m1_node )) (PreH23 : ((@NoDup Z) l_res )) (PreH24 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH25 : (0 <= ind)) (PreH26 : (ind < 211)) (PreH27 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH28 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH29 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH30 : (repr_all_heads lh bucket_map )) (PreH31 : (contain_all_correct_addrs m1_node bucket_map )) (PreH32 : (bucket_cells_nonnull h_bucks )) (PreH33 : (it <> 0)) (PreH34 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH35 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH36 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH37 : (retval <> 0)),
  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (dl_downres = ((@cons Z) (b_down) (dl_down_tail))) ”
  &&  “ (b_down <> 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top = itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down_down b_down dl_down_tail )
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_12 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down = 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top = itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  “ (b_down = 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top = itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> b_down)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_13 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z)  (PreH1 : (b_down = 0)) (PreH2 : (dl_prev = 0)) (PreH3 : (top <> itv)) (PreH4 : (retval = 1)) (PreH5 : (k = k_list)) (PreH6 : (itv <> 0)) (PreH7 : (it <> 0)) (PreH8 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH9 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH10 : (map_composable m1 m2 )) (PreH11 : (node_value_map m1_node m1 )) (PreH12 : (not_key k l_prev m1_node )) (PreH13 : ((@NoDup Z) l_res )) (PreH14 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH15 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH16 : (bucket_cells_nonnull h_bucks )) (PreH17 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH18 : (itv <> 0)) (PreH19 : (map_composable m1 m2 )) (PreH20 : (node_value_map m1_node m1 )) (PreH21 : (not_key k l_prev m1_node )) (PreH22 : ((@NoDup Z) l_res )) (PreH23 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH24 : (0 <= ind)) (PreH25 : (ind < 211)) (PreH26 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH27 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH28 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH29 : (repr_all_heads lh bucket_map )) (PreH30 : (contain_all_correct_addrs m1_node bucket_map )) (PreH31 : (bucket_cells_nonnull h_bucks )) (PreH32 : (it <> 0)) (PreH33 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH34 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH35 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH36 : (retval <> 0)),
  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dllseg top itv 0 dl_prev dl_up )
  **  ((removed) # Int  |->_)
|--
  EX (z: Z)  (l0_2: (@list Z)) ,
  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (b_down = 0) ”
  &&  “ (dl_prev = 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  (dllseg z itv top dl_prev l0_2 )
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> z)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_partial_solve_wit_14 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (key: Z) (removed: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (l0: (@list Z)) (buck: Z) (dl_up: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (lh: (@list Z)) (bucket_map: (Z -> (@option (Z * (@list Z))))) (itv: Z) (top: Z) (ind: Z) (h_bucks: Z) (it: Z) (k_list: (@list Z)) (l_resres: (@list Z)) (dl_downres: (@list Z)) (val: Z) (b_key: Z) (b_next: Z) (b_down: Z) (retval: Z) (l0_2: (@list Z)) (dl_up_prefix: (@list Z)) (dl_prev_prev: Z)  (PreH1 : (b_down = 0)) (PreH2 : (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z))))))) (PreH3 : (dl_up = ((@cons Z) (top) (l0_2)))) (PreH4 : (dl_prev <> 0)) (PreH5 : (top <> itv)) (PreH6 : (retval = 1)) (PreH7 : (k = k_list)) (PreH8 : (itv <> 0)) (PreH9 : (it <> 0)) (PreH10 : (l_res = ((@cons Z) (itv) (l_resres)))) (PreH11 : (dl_down = ((@cons Z) (itv) (dl_downres)))) (PreH12 : (map_composable m1 m2 )) (PreH13 : (node_value_map m1_node m1 )) (PreH14 : (not_key k l_prev m1_node )) (PreH15 : ((@NoDup Z) l_res )) (PreH16 : ((m1_node (k_list)) = ((@Some Z) (itv)))) (PreH17 : ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val)))) (PreH18 : (bucket_cells_nonnull h_bucks )) (PreH19 : (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0)) (PreH20 : (itv <> 0)) (PreH21 : (map_composable m1 m2 )) (PreH22 : (node_value_map m1_node m1 )) (PreH23 : (not_key k l_prev m1_node )) (PreH24 : ((@NoDup Z) l_res )) (PreH25 : (ind = ((hash_string_k (k)) % ( 211 ) ))) (PreH26 : (0 <= ind)) (PreH27 : (ind < 211)) (PreH28 : ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0)))))) (PreH29 : (l0 = ((@app Z) (l_prev) (l_res)))) (PreH30 : (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) )) (PreH31 : (repr_all_heads lh bucket_map )) (PreH32 : (contain_all_correct_addrs m1_node bucket_map )) (PreH33 : (bucket_cells_nonnull h_bucks )) (PreH34 : (it <> 0)) (PreH35 : ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z))))) (PreH36 : ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z))))) (PreH37 : ((dl_up <> (@nil Z)) -> (top <> 0))) (PreH38 : (retval <> 0)),
  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
|--
  “ (b_down = 0) ”
  &&  “ (((@cons Z) (top) (l0_2)) = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z)))))) ”
  &&  “ (dl_up = ((@cons Z) (top) (l0_2))) ”
  &&  “ (dl_prev <> 0) ”
  &&  “ (top <> itv) ”
  &&  “ (retval = 1) ”
  &&  “ (k = k_list) ”
  &&  “ (itv <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (itv) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (itv) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (itv))) ”
  &&  “ ((m2 (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  “ (itv <> 0) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ (ind = ((hash_string_k (k)) % ( 211 ) )) ”
  &&  “ (0 <= ind) ”
  &&  “ (ind < 211) ”
  &&  “ ((bucket_map (ind)) = ((@Some (Z * (@list Z))) (((@pair Z (@list Z)) (buck) (l0))))) ”
  &&  “ (l0 = ((@app Z) (l_prev) (l_res))) ”
  &&  “ (contain_all_addrs m1_node ((@app Z) (dl_up) (dl_down)) ) ”
  &&  “ (repr_all_heads lh bucket_map ) ”
  &&  “ (contain_all_correct_addrs m1_node bucket_map ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (it <> 0) ”
  &&  “ ((itv = 0) -> ((l_res = (@nil Z)) /\ (dl_down = (@nil Z)))) ”
  &&  “ ((top = itv) -> ((dl_prev = 0) /\ (dl_up = (@nil Z)))) ”
  &&  “ ((dl_up <> (@nil Z)) -> (top <> 0)) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
  **  (store_string key k )
  **  (store_string b_key k_list )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b_next)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  (sll b_next l_resres )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (itv) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (itv) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down itv dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
  **  (PtrArray.missing_i h_bucks ind 0 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((removed) # Int  |->_)
.

Definition hashtbl_remove_which_implies_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m1_node: ((@list Z) -> (@option Z)))  (l: (@list Z))  (lh: (@list Z))  (h_bucks: Z)  (top: Z)  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_addrs m1_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m1_node: ((@list Z) -> (@option Z)))  (l: (@list Z))  (lh: (@list Z))  (h_bucks: Z)  (top: Z)  (b: (Z -> (@option (Z * (@list Z))))) ,
  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_addrs m1_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
).

Definition hashtbl_remove_which_implies_wit_2 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (bucket_map: (Z -> (@option (Z * (@list Z))))) (b: Z) (it: Z) (ind: Z) (h_bucks: Z)  (PreH1 : (b <> 0)) (PreH2 : (it <> 0)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (not_key k l_prev m1_node )) (PreH6 : ((@NoDup Z) l_res )) (PreH7 : (current_bucket_suffix m1_node bucket_map ind l_prev l_res )) (PreH8 : (bucket_cells_nonnull h_bucks )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  (dll b dl_prev dl_down )
  **  ((@store_map Z Z) store_uint m2 )
  **  (sll b l_res )
|--
  EX (k_list: (@list Z))  (l_resres: (@list Z))  (dl_downres: (@list Z))  (val: Z)  (b_key: Z)  (b_next: Z)  (b_down: Z) ,
  “ (b <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (b) (l_resres))) ”
  &&  “ (dl_down = ((@cons Z) (b) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (b))) ”
  &&  “ ((m2 (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((it) # Ptr  |-> b)
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  (sllbseg (h_bucks + (ind * sizeof(PTR))) it l_prev )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> b_next)
  **  (sll b_next l_resres )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  (store_string b_key k_list )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (b) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down b dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (k: (@list Z)) (m1_node: ((@list Z) -> (@option Z))) (l_prev: (@list Z)) (l_res: (@list Z)) (dl_down: (@list Z)) (dl_prev: Z) (bucket_map: (Z -> (@option (Z * (@list Z))))) (b: Z) (it: Z) (ind: Z) (h_bucks: Z) (x: Z) (l0: (@list Z))  (PreH1 : (b = x)) (PreH2 : (l_res = ((@cons Z) (x) (l0)))) (PreH3 : (b = x)) (PreH4 : (b <> 0)) (PreH5 : (it <> 0)) (PreH6 : (map_composable m1 m2 )) (PreH7 : (node_value_map m1_node m1 )) (PreH8 : (not_key k l_prev m1_node )) (PreH9 : ((@NoDup Z) l_res )) (PreH10 : (current_bucket_suffix m1_node bucket_map ind l_prev l_res )) (PreH11 : (bucket_cells_nonnull h_bucks )),
  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  (dll b dl_prev dl_down )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (k_list: (@list Z))  (dl_downres: (@list Z))  (val: Z)  (b_key: Z)  (b_down: Z) ,
  “ (valid_string k_list ) ”
  &&  “ (b <> 0) ”
  &&  “ (it <> 0) ”
  &&  “ (l_res = ((@cons Z) (b) (l0))) ”
  &&  “ (dl_down = ((@cons Z) (b) (dl_downres))) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (not_key k l_prev m1_node ) ”
  &&  “ ((@NoDup Z) l_res ) ”
  &&  “ ((m1_node (k_list)) = ((@Some Z) (b))) ”
  &&  “ ((m2 (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (val))) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  “ (&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  (CharArray.full b_key ((string_length (k_list)) + 1 ) (c_string (k_list)) )
  **  ((@store_map_missing_i Z (Z * (@list Z))) store_sll bucket_map ind )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> val)
  **  ((@store_map_missing_i Z Z) store_uint m2 &(((RE_const (b) (FET_struct "blist"))) ->ₛ "val") )
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down)
  **  ((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev)
  **  (dll b_down b dl_downres )
  **  ((@store_map_missing_i (@list Z) Z) store_name m1_node k_list )
).

Definition hashtbl_remove_which_implies_wit_3 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (dl_up: (@list Z)) (dl_up_tail: (@list Z)) (dl_prev: Z) (top: Z) (top_next: Z) (b: Z)  (PreH1 : (dl_prev <> 0)) (PreH2 : (top <> 0)) (PreH3 : (dl_up = ((@cons Z) (top) (dl_up_tail)))),
  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_next)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dllseg top_next b top dl_prev dl_up_tail )
|--
  EX (dl_up_prefix: (@list Z))  (dl_prev_prev: Z) ,
  “ (dl_up = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z)))))) ”
  &&  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (dl_up: (@list Z)) (dl_up_tail: (@list Z)) (dl_prev: Z) (top: Z) (top_next: Z) (b: Z)  (PreH1 : (dl_prev <> 0)) (PreH2 : (top <> 0)) (PreH3 : (dl_up = ((@cons Z) (top) (dl_up_tail)))),
  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> top_next)
  **  ((&(((RE_const (top) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)
  **  (dllseg top_next b top dl_prev dl_up_tail )
|--
  EX (dl_up_prefix: (@list Z))  (dl_prev_prev: Z) ,
  “ (dl_up = ((@app Z) (dl_up_prefix) (((@cons Z) (dl_prev) ((@nil Z)))))) ”
  &&  (dllseg top dl_prev 0 dl_prev_prev dl_up_prefix )
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b)
  **  ((&(((RE_const (dl_prev) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> dl_prev_prev)
).

Definition hashtbl_remove_which_implies_wit_4 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (b_down: Z) (dl_downres: (@list Z)) (b: Z)  (PreH1 : (b_down <> 0)),
  (dll b_down b dl_downres )
|--
  EX (b_down_down: Z)  (dl_down_tail: (@list Z)) ,
  “ (dl_downres = ((@cons Z) (b_down) (dl_down_tail))) ”
  &&  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> b)
  **  (dll b_down_down b_down dl_down_tail )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (b_down: Z) (dl_downres: (@list Z)) (b: Z)  (PreH1 : (b_down <> 0)),
  (dll b_down b dl_downres )
|--
  EX (b_down_down: Z)  (dl_down_tail: (@list Z)) ,
  “ (dl_downres = ((@cons Z) (b_down) (dl_down_tail))) ”
  &&  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> b_down_down)
  **  ((&(((RE_const (b_down) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> b)
  **  (dll b_down_down b_down dl_down_tail )
).

(*----- Function hashtbl_free_blist -----*)

Definition hashtbl_free_blist_safety_wit_1 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z)  (PreH1 : (key_list_for_addrs m1 l ks )),
  ((( &( "bl" ) )) # Ptr  |-> bl)
  **  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_free_blist_return_wit_1 :=
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z)))  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
|--
  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z)))  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
|--
  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_free_blist_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z)))  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
|--
  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_free_blist_return_wit_2 :=
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z)  (PreH1 : (bl = 0)) (PreH2 : (key_list_for_addrs m1 l ks )),
  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z)))  (PreH1 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (l = (@nil Z)) ”
  &&  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
).

Definition hashtbl_free_blist_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z)))  (PreH1 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (l = (@nil Z)) ”
.

Definition hashtbl_free_blist_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z)))  (PreH1 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_free_blist_partial_solve_wit_1 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z)  (PreH1 : (bl <> 0)) (PreH2 : (key_list_for_addrs m1 l ks )),
  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (key_list_for_addrs m1 l ks ) ”
  &&  “ (bl <> 0) ”
  &&  “ (bl <> 0) ”
  &&  “ (key_list_for_addrs m1 l ks ) ”
  &&  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_free_blist_partial_solve_wit_2 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z))) (bl_key: Z) (bl_next: Z)  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
  **  (sll bl_next l1 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  (store_string bl_key k1 )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_map (m1) (k1)) )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 ) ”
  &&  “ (l = ((@cons Z) (bl) (l1))) ”
  &&  “ (ks = ((@cons (@list Z)) (k1) (ks1))) ”
  &&  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 ) ”
  &&  “ ((m1 (k1)) = ((@Some Z) (bl))) ”
  &&  “ (bl <> 0) ”
  &&  “ (key_list_for_addrs m1 l ks ) ”
  &&  (sll bl_next l1 )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_map (m1) (k1)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  (store_string bl_key k1 )
.

Definition hashtbl_free_blist_partial_solve_wit_3 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z))) (bl_key: Z) (bl_next: Z)  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  (store_string bl_key k1 )
|--
  “ (l = ((@cons Z) (bl) (l1))) ”
  &&  “ (ks = ((@cons (@list Z)) (k1) (ks1))) ”
  &&  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 ) ”
  &&  “ ((m1 (k1)) = ((@Some Z) (bl))) ”
  &&  “ (bl <> 0) ”
  &&  “ (key_list_for_addrs m1 l ks ) ”
  &&  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string bl_key k1 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
.

Definition hashtbl_free_blist_partial_solve_wit_4 :=
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (l1: (@list Z)) (k1: (@list Z)) (ks1: (@list (@list Z))) (bl_next: Z)  (PreH1 : (l = ((@cons Z) (bl) (l1)))) (PreH2 : (ks = ((@cons (@list Z)) (k1) (ks1)))) (PreH3 : (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 )) (PreH4 : ((m1 (k1)) = ((@Some Z) (bl)))) (PreH5 : (bl <> 0)) (PreH6 : (key_list_for_addrs m1 l ks )),
  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
|--
  “ (l = ((@cons Z) (bl) (l1))) ”
  &&  “ (ks = ((@cons (@list Z)) (k1) (ks1))) ”
  &&  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 ) ”
  &&  “ ((m1 (k1)) = ((@Some Z) (bl))) ”
  &&  “ (bl <> 0) ”
  &&  “ (key_list_for_addrs m1 l ks ) ”
  &&  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys ((KP.remove_map (m1) (k1))) (ks1)) )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_free_blist_which_implies_wit_1 :=
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z)  (PreH1 : (key_list_for_addrs m1 l ks )) (PreH2 : (bl <> 0)),
  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
|--
  EX (l1: (@list Z))  (k1: (@list Z))  (ks1: (@list (@list Z)))  (bl_key: Z)  (bl_next: Z) ,
  “ (l = ((@cons Z) (bl) (l1))) ”
  &&  “ (ks = ((@cons (@list Z)) (k1) (ks1))) ”
  &&  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l1 ks1 ) ”
  &&  “ ((m1 (k1)) = ((@Some Z) (bl))) ”
  &&  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> bl_next)
  **  (sll bl_next l1 )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  (store_string bl_key k1 )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_map (m1) (k1)) )
) \/
(
forall (l: (@list Z)) (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (ks: (@list (@list Z))) (bl: Z) (x: Z) (l0: (@list Z))  (PreH1 : (bl = x)) (PreH2 : (l = ((@cons Z) (x) (l0)))) (PreH3 : (bl = x)) (PreH4 : (key_list_for_addrs m1 l ks )) (PreH5 : (bl <> 0)),
  ((@store_map (@list Z) Z) store_name m1 )
|--
  EX (k1: (@list Z))  (ks1: (@list (@list Z)))  (bl_key: Z) ,
  “ (valid_string k1 ) ”
  &&  “ (l = ((@cons Z) (bl) (l0))) ”
  &&  “ (ks = ((@cons (@list Z)) (k1) (ks1))) ”
  &&  “ (key_list_for_addrs (KP.remove_map (m1) (k1)) l0 ks1 ) ”
  &&  “ ((m1 (k1)) = ((@Some Z) (bl))) ”
  &&  (CharArray.full bl_key ((string_length (k1)) + 1 ) (c_string (k1)) )
  **  ((&(((RE_const (bl) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> bl_key)
  **  ((@store_map (@list Z) Z) store_name (KP.remove_map (m1) (k1)) )
).

(*----- Function hashtbl_clear -----*)

Definition hashtbl_clear_safety_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (lh: (@list Z)) (h_bucks: Z) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z)  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (contain_all_addrs m1_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (bucket_cells_nonnull h_bucks )) (PreH6 : (map_composable m1 m2 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_safety_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (lh: (@list Z)) (h_bucks: Z) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z)  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (contain_all_addrs m1_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (bucket_cells_nonnull h_bucks )) (PreH6 : (map_composable m1 m2 )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_safety_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (map_composable m1 m2 )) (PreH2 : (node_value_map m1_node m1 )) (PreH3 : (contain_all_correct_addrs m1_node b )) (PreH4 : (repr_all_heads lh b )) (PreH5 : (remaining_after_bucket_index m1_node m_rem i )) (PreH6 : (i >= 0)) (PreH7 : (i < 211)) (PreH8 : (key_list_for_addrs m_rem li ks_i )) (PreH9 : (current_bucket_key_list m_rem b i li ks_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_clear_safety_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (map_composable m1 m2 )) (PreH2 : (node_value_map m1_node m1 )) (PreH3 : (contain_all_correct_addrs m1_node b )) (PreH4 : (repr_all_heads lh b )) (PreH5 : (remaining_after_bucket_index m1_node m_rem i )) (PreH6 : (i >= 211)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
|--
  “ (211 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 211) ”
.

Definition hashtbl_clear_safety_wit_5 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 0)) (PreH8 : (i < 211)) (PreH9 : (key_list_for_addrs m_rem li ks_i )) (PreH10 : (current_bucket_key_list m_rem b i li ks_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
|--
  “ False ”
.

Definition hashtbl_clear_safety_wit_6 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i < 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
|--
  “ False ”
.

Definition hashtbl_clear_safety_wit_7 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i < 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 0)) (PreH8 : (i < 211)) (PreH9 : (key_list_for_addrs m_rem li ks_i )) (PreH10 : (current_bucket_key_list m_rem b i li ks_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_safety_wit_8 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i < 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
|--
  “ False ”
.

Definition hashtbl_clear_safety_wit_9 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (i) (buck_i) (lh)) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_safety_wit_10 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) (buck_i) (lh)))) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition hashtbl_clear_safety_wit_11 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) (buck_i) (lh)))) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hashtbl_clear_safety_wit_12 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_safety_wit_13 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hashtbl_clear_entail_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (lh: (@list Z)) (h_bucks: Z) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z)  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (contain_all_addrs m1_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (bucket_cells_nonnull h_bucks )) (PreH6 : (map_composable m1 m2 )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (m_rem: ((@list Z) -> (@option Z)))  (li: (@list Z))  (buck_i: Z)  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (l_2: (@list Z))  (ks_i: (@list (@list Z)))  (top_2: Z)  (h_bucks_2: Z) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 b_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem 0 ) ”
  &&  “ (0 >= 0) ”
  &&  “ (0 < 211) ”
  &&  “ (key_list_for_addrs m_rem li ks_i ) ”
  &&  “ (current_bucket_key_list m_rem b_2 0 li ks_i ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dll top_2 0 l_2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  (PtrArray.missing_i h_bucks_2 0 0 211 lh_2 )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b_2 0 )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks_2 + (0 * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (m1_node: ((@list Z) -> (@option Z))) (lh: (@list Z)) (h_bucks: Z) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z)  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (contain_all_addrs m1_node l )) (PreH3 : (repr_all_heads lh b )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (bucket_cells_nonnull h_bucks )) (PreH6 : (map_composable m1 m2 )),
  (PtrArray.missing_i h_bucks 0 0 211 lh )
  **  (dll top 0 l )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
  **  ((@store_map Z Z) store_uint m2 )
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (m_rem: ((@list Z) -> (@option Z)))  (li: (@list Z))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (l_2: (@list Z))  (ks_i: (@list (@list Z))) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 b_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem 0 ) ”
  &&  “ (0 >= 0) ”
  &&  “ (0 < 211) ”
  &&  “ (key_list_for_addrs m_rem li ks_i ) ”
  &&  “ (current_bucket_key_list m_rem b_2 0 li ks_i ) ”
  &&  (dll top 0 l_2 )
  **  (PtrArray.missing_i h_bucks 0 0 211 lh_2 )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b_2 0 )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (sll (Znth 0 lh 0) li )
).

Definition hashtbl_clear_entail_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) (buck_i) (lh)))) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
|--
  (EX (m1_node_2: ((@list Z) -> (@option Z)))  (m_rem_2: ((@list Z) -> (@option Z)))  (li_2: (@list Z))  (buck_i_2: Z)  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (l_2: (@list Z))  (ks_i_2: (@list (@list Z)))  (top_2: Z)  (h_bucks_2: Z) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 b_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem_2 (i + 1 ) ) ”
  &&  “ ((i + 1 ) >= 0) ”
  &&  “ ((i + 1 ) < 211) ”
  &&  “ (key_list_for_addrs m_rem_2 li_2 ks_i_2 ) ”
  &&  “ (current_bucket_key_list m_rem_2 b_2 (i + 1 ) li_2 ks_i_2 ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dll top_2 0 l_2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_2)
  **  (PtrArray.missing_i h_bucks_2 (i + 1 ) 0 211 lh_2 )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b_2 (i + 1 ) )
  **  ((@store_map (@list Z) Z) store_name m_rem_2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks_2 + ((i + 1 ) * sizeof(PTR)))) # Ptr  |-> buck_i_2)
  **  (sll buck_i_2 li_2 ))
  ||
  (EX (m1_node_2: ((@list Z) -> (@option Z)))  (m_rem_2: ((@list Z) -> (@option Z)))  (lh_2: (@list Z))  (b_2: (Z -> (@option (Z * (@list Z)))))  (l_2: (@list Z))  (top_2: Z)  (h_bucks_3: Z) ,
  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node_2 b_2 ) ”
  &&  “ (repr_all_heads lh_2 b_2 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem_2 (i + 1 ) ) ”
  &&  “ ((i + 1 ) >= 211) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_2)
  **  (dll top_2 0 l_2 )
  **  ((@store_map (@list Z) Z) store_name m_rem_2 )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks_3)
  **  (PtrArray.full h_bucks_3 211 lh_2 ))
.

Definition hashtbl_clear_return_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (l_2: (@list Z))  (m_rem_2: ((@list Z) -> (@option Z)))  (list_head: Z) ,
  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem_2 211 ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  (dll list_head 0 l_2 )
  **  ((@store_map (@list Z) Z) store_name m_rem_2 )
  **  ((@store_map Z Z) store_uint m2 )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (i: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  TT && emp 
|--
  EX (m1_node_2: ((@list Z) -> (@option Z)))  (m_rem_2: ((@list Z) -> (@option Z))) ,
  “ (node_value_map m1_node_2 m1 ) ”
  &&  “ (remaining_after_bucket_index m1_node_2 m_rem 211 ) ”
  &&  emp
).

Definition hashtbl_clear_partial_solve_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z)  (PreH1 : (map_composable m1 m2 )),
  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition hashtbl_clear_partial_solve_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
  **  (sll buck_i li )
|--
  “ (key_list_for_addrs m_rem li ks_i ) ”
  &&  “ (i >= 0) ”
  &&  “ (i < 211) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (remaining_after_bucket_index m1_node m_rem i ) ”
  &&  “ (i >= 0) ”
  &&  “ (i < 211) ”
  &&  “ (key_list_for_addrs m_rem li ks_i ) ”
  &&  “ (current_bucket_key_list m_rem b i li ks_i ) ”
  &&  (sll buck_i li )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.missing_i h_bucks i 0 211 lh )
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
  **  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |-> buck_i)
.

Definition hashtbl_clear_partial_solve_wit_3 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (li: (@list Z)) (buck_i: Z) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (ks_i: (@list (@list Z))) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 211)) (PreH3 : (map_composable m1 m2 )) (PreH4 : (node_value_map m1_node m1 )) (PreH5 : (contain_all_correct_addrs m1_node b )) (PreH6 : (repr_all_heads lh b )) (PreH7 : (remaining_after_bucket_index m1_node m_rem i )) (PreH8 : (i >= 0)) (PreH9 : (i < 211)) (PreH10 : (key_list_for_addrs m_rem li ks_i )) (PreH11 : (current_bucket_key_list m_rem b i li ks_i )),
  (PtrArray.full h_bucks 211 ((@replace_Znth Z) (i) (buck_i) (lh)) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
|--
  “ (i >= 0) ”
  &&  “ (i < 211) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (remaining_after_bucket_index m1_node m_rem i ) ”
  &&  “ (i >= 0) ”
  &&  “ (i < 211) ”
  &&  “ (key_list_for_addrs m_rem li ks_i ) ”
  &&  “ (current_bucket_key_list m_rem b i li ks_i ) ”
  &&  (((h_bucks + (i * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i h_bucks i 0 211 ((@replace_Znth Z) (i) (buck_i) (lh)) )
  **  ((@store_map (@list Z) Z) store_name (KP.remove_keys (m_rem) (ks_i)) )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  ((@store_map_missing_first_i_Z (Z * (@list Z))) store_sll b i )
.

Definition hashtbl_clear_partial_solve_wit_4 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z))) (lh: (@list Z)) (b: (Z -> (@option (Z * (@list Z))))) (l: (@list Z)) (top: Z) (i: Z) (h_bucks: Z)  (PreH1 : (i >= 211)) (PreH2 : (map_composable m1 m2 )) (PreH3 : (node_value_map m1_node m1 )) (PreH4 : (contain_all_correct_addrs m1_node b )) (PreH5 : (repr_all_heads lh b )) (PreH6 : (remaining_after_bucket_index m1_node m_rem i )) (PreH7 : (i >= 211)),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
|--
  “ (i >= 211) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (remaining_after_bucket_index m1_node m_rem i ) ”
  &&  “ (i >= 211) ”
  &&  (PtrArray.full h_bucks 211 lh )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
.

Definition hashtbl_clear_which_implies_wit_1 :=
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m1_node: ((@list Z) -> (@option Z)))  (lh: (@list Z))  (h_bucks: Z)  (b: (Z -> (@option (Z * (@list Z)))))  (l: (@list Z))  (top: Z) ,
  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_addrs m1_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
) \/
(
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) ,
  (store_hash_skeleton h m1 )
|--
  EX (m1_node: ((@list Z) -> (@option Z)))  (lh: (@list Z))  (h_bucks: Z)  (b: (Z -> (@option (Z * (@list Z)))))  (l: (@list Z))  (top: Z) ,
  “ (node_value_map m1_node m1 ) ”
  &&  “ (contain_all_addrs m1_node l ) ”
  &&  “ (repr_all_heads lh b ) ”
  &&  “ (contain_all_correct_addrs m1_node b ) ”
  &&  “ (bucket_cells_nonnull h_bucks ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top)
  **  (dll top 0 l )
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> h_bucks)
  **  (PtrArray.full h_bucks 211 lh )
  **  ((@store_map Z (Z * (@list Z))) store_sll b )
  **  ((@store_map (@list Z) Z) store_name m1_node )
).

(*----- Function free_hashtbl -----*)

Definition free_hashtbl_return_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (m1_node: ((@list Z) -> (@option Z))) (m_rem: ((@list Z) -> (@option Z)))  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (remaining_after_bucket_index m1_node m_rem 211 )) (PreH3 : (map_composable m1 m2 )),
  TT && emp 
|--
  TT && emp 
.

Definition free_hashtbl_partial_solve_wit_1 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z)  (PreH1 : (map_composable m1 m2 )),
  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (map_composable m1 m2 ) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
.

Definition free_hashtbl_partial_solve_wit_2 :=
forall (m1: ((@list Z) -> (@option Z))) (m2: (Z -> (@option Z))) (h: Z) (m1_node: ((@list Z) -> (@option Z))) (l: (@list Z)) (m_rem: ((@list Z) -> (@option Z))) (list_head: Z)  (PreH1 : (node_value_map m1_node m1 )) (PreH2 : (remaining_after_bucket_index m1_node m_rem 211 )) (PreH3 : (map_composable m1 m2 )),
  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  (dll list_head 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
|--
  “ (node_value_map m1_node m1 ) ”
  &&  “ (remaining_after_bucket_index m1_node m_rem 211 ) ”
  &&  “ (map_composable m1 m2 ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  (dll list_head 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )
.

Module Type VC_Correct.

Include hashtbl_Strategy_Correct.

Axiom proof_of_create_bucks_safety_wit_1 : create_bucks_safety_wit_1.
Axiom proof_of_create_bucks_safety_wit_2 : create_bucks_safety_wit_2.
Axiom proof_of_create_bucks_safety_wit_3 : create_bucks_safety_wit_3.
Axiom proof_of_create_bucks_safety_wit_4 : create_bucks_safety_wit_4.
Axiom proof_of_create_bucks_safety_wit_5 : create_bucks_safety_wit_5.
Axiom proof_of_create_bucks_entail_wit_1 : create_bucks_entail_wit_1.
Axiom proof_of_create_bucks_entail_wit_2 : create_bucks_entail_wit_2.
Axiom proof_of_create_bucks_return_wit_1 : create_bucks_return_wit_1.
Axiom proof_of_create_bucks_partial_solve_wit_1 : create_bucks_partial_solve_wit_1.
Axiom proof_of_create_bucks_partial_solve_wit_2 : create_bucks_partial_solve_wit_2.
Axiom proof_of_init_hashtbl_safety_wit_1 : init_hashtbl_safety_wit_1.
Axiom proof_of_init_hashtbl_safety_wit_2 : init_hashtbl_safety_wit_2.
Axiom proof_of_init_hashtbl_return_wit_1 : init_hashtbl_return_wit_1.
Axiom proof_of_init_hashtbl_partial_solve_wit_1 : init_hashtbl_partial_solve_wit_1.
Axiom proof_of_create_hashtbl_entail_wit_1 : create_hashtbl_entail_wit_1.
Axiom proof_of_create_hashtbl_return_wit_1 : create_hashtbl_return_wit_1.
Axiom proof_of_create_hashtbl_partial_solve_wit_1 : create_hashtbl_partial_solve_wit_1.
Axiom proof_of_create_hashtbl_partial_solve_wit_2 : create_hashtbl_partial_solve_wit_2.
Axiom proof_of_hashtbl_add_safety_wit_1 : hashtbl_add_safety_wit_1.
Axiom proof_of_hashtbl_add_safety_wit_2 : hashtbl_add_safety_wit_2.
Axiom proof_of_hashtbl_add_safety_wit_3 : hashtbl_add_safety_wit_3.
Axiom proof_of_hashtbl_add_safety_wit_4 : hashtbl_add_safety_wit_4.
Axiom proof_of_hashtbl_add_entail_wit_1 : hashtbl_add_entail_wit_1.
Axiom proof_of_hashtbl_add_return_wit_1 : hashtbl_add_return_wit_1.
Axiom proof_of_hashtbl_add_return_wit_2 : hashtbl_add_return_wit_2.
Axiom proof_of_hashtbl_add_partial_solve_wit_1 : hashtbl_add_partial_solve_wit_1.
Axiom proof_of_hashtbl_add_partial_solve_wit_2 : hashtbl_add_partial_solve_wit_2.
Axiom proof_of_hashtbl_add_partial_solve_wit_3 : hashtbl_add_partial_solve_wit_3.
Axiom proof_of_hashtbl_add_partial_solve_wit_4 : hashtbl_add_partial_solve_wit_4.
Axiom proof_of_hashtbl_add_partial_solve_wit_5 : hashtbl_add_partial_solve_wit_5.
Axiom proof_of_hashtbl_add_partial_solve_wit_6 : hashtbl_add_partial_solve_wit_6.
Axiom proof_of_hashtbl_add_partial_solve_wit_7 : hashtbl_add_partial_solve_wit_7.
Axiom proof_of_hashtbl_add_partial_solve_wit_8 : hashtbl_add_partial_solve_wit_8.
Axiom proof_of_hashtbl_add_which_implies_wit_1 : hashtbl_add_which_implies_wit_1.
Axiom proof_of_hashtbl_add_which_implies_wit_2 : hashtbl_add_which_implies_wit_2.
Axiom proof_of_hashtbl_find_safety_wit_1 : hashtbl_find_safety_wit_1.
Axiom proof_of_hashtbl_find_safety_wit_2 : hashtbl_find_safety_wit_2.
Axiom proof_of_hashtbl_find_safety_wit_3 : hashtbl_find_safety_wit_3.
Axiom proof_of_hashtbl_find_safety_wit_4 : hashtbl_find_safety_wit_4.
Axiom proof_of_hashtbl_find_safety_wit_5 : hashtbl_find_safety_wit_5.
Axiom proof_of_hashtbl_find_safety_wit_6 : hashtbl_find_safety_wit_6.
Axiom proof_of_hashtbl_find_safety_wit_7 : hashtbl_find_safety_wit_7.
Axiom proof_of_hashtbl_find_safety_wit_8 : hashtbl_find_safety_wit_8.
Axiom proof_of_hashtbl_find_safety_wit_9 : hashtbl_find_safety_wit_9.
Axiom proof_of_hashtbl_find_safety_wit_10 : hashtbl_find_safety_wit_10.
Axiom proof_of_hashtbl_find_safety_wit_11 : hashtbl_find_safety_wit_11.
Axiom proof_of_hashtbl_find_entail_wit_1 : hashtbl_find_entail_wit_1.
Axiom proof_of_hashtbl_find_entail_wit_2 : hashtbl_find_entail_wit_2.
Axiom proof_of_hashtbl_find_entail_wit_3 : hashtbl_find_entail_wit_3.
Axiom proof_of_hashtbl_find_entail_wit_4_1 : hashtbl_find_entail_wit_4_1.
Axiom proof_of_hashtbl_find_entail_wit_4_2 : hashtbl_find_entail_wit_4_2.
Axiom proof_of_hashtbl_find_entail_wit_4_3 : hashtbl_find_entail_wit_4_3.
Axiom proof_of_hashtbl_find_entail_wit_4_4 : hashtbl_find_entail_wit_4_4.
Axiom proof_of_hashtbl_find_entail_wit_5_1 : hashtbl_find_entail_wit_5_1.
Axiom proof_of_hashtbl_find_entail_wit_5_2 : hashtbl_find_entail_wit_5_2.
Axiom proof_of_hashtbl_find_entail_wit_5_3 : hashtbl_find_entail_wit_5_3.
Axiom proof_of_hashtbl_find_entail_wit_5_4 : hashtbl_find_entail_wit_5_4.
Axiom proof_of_hashtbl_find_entail_wit_6_1 : hashtbl_find_entail_wit_6_1.
Axiom proof_of_hashtbl_find_entail_wit_6_2 : hashtbl_find_entail_wit_6_2.
Axiom proof_of_hashtbl_find_return_wit_1 : hashtbl_find_return_wit_1.
Axiom proof_of_hashtbl_find_return_wit_2 : hashtbl_find_return_wit_2.
Axiom proof_of_hashtbl_find_return_wit_3 : hashtbl_find_return_wit_3.
Axiom proof_of_hashtbl_find_partial_solve_wit_1 : hashtbl_find_partial_solve_wit_1.
Axiom proof_of_hashtbl_find_partial_solve_wit_2 : hashtbl_find_partial_solve_wit_2.
Axiom proof_of_hashtbl_find_partial_solve_wit_3 : hashtbl_find_partial_solve_wit_3.
Axiom proof_of_hashtbl_find_partial_solve_wit_4 : hashtbl_find_partial_solve_wit_4.
Axiom proof_of_hashtbl_find_partial_solve_wit_5 : hashtbl_find_partial_solve_wit_5.
Axiom proof_of_hashtbl_find_partial_solve_wit_6 : hashtbl_find_partial_solve_wit_6.
Axiom proof_of_hashtbl_find_partial_solve_wit_7 : hashtbl_find_partial_solve_wit_7.
Axiom proof_of_hashtbl_find_partial_solve_wit_8 : hashtbl_find_partial_solve_wit_8.
Axiom proof_of_hashtbl_find_which_implies_wit_1 : hashtbl_find_which_implies_wit_1.
Axiom proof_of_hashtbl_findref_safety_wit_1 : hashtbl_findref_safety_wit_1.
Axiom proof_of_hashtbl_findref_safety_wit_2 : hashtbl_findref_safety_wit_2.
Axiom proof_of_hashtbl_findref_safety_wit_3 : hashtbl_findref_safety_wit_3.
Axiom proof_of_hashtbl_findref_safety_wit_4 : hashtbl_findref_safety_wit_4.
Axiom proof_of_hashtbl_findref_safety_wit_5 : hashtbl_findref_safety_wit_5.
Axiom proof_of_hashtbl_findref_safety_wit_6 : hashtbl_findref_safety_wit_6.
Axiom proof_of_hashtbl_findref_entail_wit_1 : hashtbl_findref_entail_wit_1.
Axiom proof_of_hashtbl_findref_entail_wit_2_1 : hashtbl_findref_entail_wit_2_1.
Axiom proof_of_hashtbl_findref_entail_wit_2_2 : hashtbl_findref_entail_wit_2_2.
Axiom proof_of_hashtbl_findref_entail_wit_3_1 : hashtbl_findref_entail_wit_3_1.
Axiom proof_of_hashtbl_findref_entail_wit_3_2 : hashtbl_findref_entail_wit_3_2.
Axiom proof_of_hashtbl_findref_entail_wit_4 : hashtbl_findref_entail_wit_4.
Axiom proof_of_hashtbl_findref_entail_wit_5 : hashtbl_findref_entail_wit_5.
Axiom proof_of_hashtbl_findref_return_wit_1 : hashtbl_findref_return_wit_1.
Axiom proof_of_hashtbl_findref_return_wit_2 : hashtbl_findref_return_wit_2.
Axiom proof_of_hashtbl_findref_return_wit_3 : hashtbl_findref_return_wit_3.
Axiom proof_of_hashtbl_findref_partial_solve_wit_1 : hashtbl_findref_partial_solve_wit_1.
Axiom proof_of_hashtbl_findref_partial_solve_wit_2 : hashtbl_findref_partial_solve_wit_2.
Axiom proof_of_hashtbl_findref_partial_solve_wit_3_pure : hashtbl_findref_partial_solve_wit_3_pure.
Axiom proof_of_hashtbl_findref_partial_solve_wit_3 : hashtbl_findref_partial_solve_wit_3.
Axiom proof_of_hashtbl_findref_partial_solve_wit_4 : hashtbl_findref_partial_solve_wit_4.
Axiom proof_of_hashtbl_findref_partial_solve_wit_5 : hashtbl_findref_partial_solve_wit_5.
Axiom proof_of_hashtbl_findref_partial_solve_wit_6 : hashtbl_findref_partial_solve_wit_6.
Axiom proof_of_hashtbl_findref_partial_solve_wit_7 : hashtbl_findref_partial_solve_wit_7.
Axiom proof_of_hashtbl_findref_partial_solve_wit_8 : hashtbl_findref_partial_solve_wit_8.
Axiom proof_of_hashtbl_findref_partial_solve_wit_9 : hashtbl_findref_partial_solve_wit_9.
Axiom proof_of_hashtbl_findref_which_implies_wit_1 : hashtbl_findref_which_implies_wit_1.
Axiom proof_of_hashtbl_findref_which_implies_wit_2 : hashtbl_findref_which_implies_wit_2.
Axiom proof_of_hashtbl_findref_which_implies_wit_3 : hashtbl_findref_which_implies_wit_3.
Axiom proof_of_hashtbl_remove_safety_wit_1 : hashtbl_remove_safety_wit_1.
Axiom proof_of_hashtbl_remove_safety_wit_2 : hashtbl_remove_safety_wit_2.
Axiom proof_of_hashtbl_remove_safety_wit_3 : hashtbl_remove_safety_wit_3.
Axiom proof_of_hashtbl_remove_safety_wit_4 : hashtbl_remove_safety_wit_4.
Axiom proof_of_hashtbl_remove_safety_wit_5 : hashtbl_remove_safety_wit_5.
Axiom proof_of_hashtbl_remove_safety_wit_6 : hashtbl_remove_safety_wit_6.
Axiom proof_of_hashtbl_remove_safety_wit_7 : hashtbl_remove_safety_wit_7.
Axiom proof_of_hashtbl_remove_safety_wit_8 : hashtbl_remove_safety_wit_8.
Axiom proof_of_hashtbl_remove_safety_wit_9 : hashtbl_remove_safety_wit_9.
Axiom proof_of_hashtbl_remove_safety_wit_10 : hashtbl_remove_safety_wit_10.
Axiom proof_of_hashtbl_remove_safety_wit_11 : hashtbl_remove_safety_wit_11.
Axiom proof_of_hashtbl_remove_safety_wit_12 : hashtbl_remove_safety_wit_12.
Axiom proof_of_hashtbl_remove_safety_wit_13 : hashtbl_remove_safety_wit_13.
Axiom proof_of_hashtbl_remove_safety_wit_14 : hashtbl_remove_safety_wit_14.
Axiom proof_of_hashtbl_remove_safety_wit_15 : hashtbl_remove_safety_wit_15.
Axiom proof_of_hashtbl_remove_safety_wit_16 : hashtbl_remove_safety_wit_16.
Axiom proof_of_hashtbl_remove_safety_wit_17 : hashtbl_remove_safety_wit_17.
Axiom proof_of_hashtbl_remove_safety_wit_18 : hashtbl_remove_safety_wit_18.
Axiom proof_of_hashtbl_remove_safety_wit_19 : hashtbl_remove_safety_wit_19.
Axiom proof_of_hashtbl_remove_entail_wit_1 : hashtbl_remove_entail_wit_1.
Axiom proof_of_hashtbl_remove_entail_wit_2_1 : hashtbl_remove_entail_wit_2_1.
Axiom proof_of_hashtbl_remove_entail_wit_2_2 : hashtbl_remove_entail_wit_2_2.
Axiom proof_of_hashtbl_remove_entail_wit_3_1 : hashtbl_remove_entail_wit_3_1.
Axiom proof_of_hashtbl_remove_entail_wit_3_2 : hashtbl_remove_entail_wit_3_2.
Axiom proof_of_hashtbl_remove_entail_wit_4 : hashtbl_remove_entail_wit_4.
Axiom proof_of_hashtbl_remove_return_wit_1 : hashtbl_remove_return_wit_1.
Axiom proof_of_hashtbl_remove_return_wit_2 : hashtbl_remove_return_wit_2.
Axiom proof_of_hashtbl_remove_return_wit_3 : hashtbl_remove_return_wit_3.
Axiom proof_of_hashtbl_remove_return_wit_4 : hashtbl_remove_return_wit_4.
Axiom proof_of_hashtbl_remove_return_wit_5 : hashtbl_remove_return_wit_5.
Axiom proof_of_hashtbl_remove_return_wit_6 : hashtbl_remove_return_wit_6.
Axiom proof_of_hashtbl_remove_return_wit_7 : hashtbl_remove_return_wit_7.
Axiom proof_of_hashtbl_remove_partial_solve_wit_1 : hashtbl_remove_partial_solve_wit_1.
Axiom proof_of_hashtbl_remove_partial_solve_wit_2 : hashtbl_remove_partial_solve_wit_2.
Axiom proof_of_hashtbl_remove_partial_solve_wit_3_pure : hashtbl_remove_partial_solve_wit_3_pure.
Axiom proof_of_hashtbl_remove_partial_solve_wit_3 : hashtbl_remove_partial_solve_wit_3.
Axiom proof_of_hashtbl_remove_partial_solve_wit_4 : hashtbl_remove_partial_solve_wit_4.
Axiom proof_of_hashtbl_remove_partial_solve_wit_5_pure : hashtbl_remove_partial_solve_wit_5_pure.
Axiom proof_of_hashtbl_remove_partial_solve_wit_5 : hashtbl_remove_partial_solve_wit_5.
Axiom proof_of_hashtbl_remove_partial_solve_wit_6 : hashtbl_remove_partial_solve_wit_6.
Axiom proof_of_hashtbl_remove_partial_solve_wit_7 : hashtbl_remove_partial_solve_wit_7.
Axiom proof_of_hashtbl_remove_partial_solve_wit_8 : hashtbl_remove_partial_solve_wit_8.
Axiom proof_of_hashtbl_remove_partial_solve_wit_9 : hashtbl_remove_partial_solve_wit_9.
Axiom proof_of_hashtbl_remove_partial_solve_wit_10 : hashtbl_remove_partial_solve_wit_10.
Axiom proof_of_hashtbl_remove_partial_solve_wit_11 : hashtbl_remove_partial_solve_wit_11.
Axiom proof_of_hashtbl_remove_partial_solve_wit_12 : hashtbl_remove_partial_solve_wit_12.
Axiom proof_of_hashtbl_remove_partial_solve_wit_13 : hashtbl_remove_partial_solve_wit_13.
Axiom proof_of_hashtbl_remove_partial_solve_wit_14 : hashtbl_remove_partial_solve_wit_14.
Axiom proof_of_hashtbl_remove_which_implies_wit_1 : hashtbl_remove_which_implies_wit_1.
Axiom proof_of_hashtbl_remove_which_implies_wit_2 : hashtbl_remove_which_implies_wit_2.
Axiom proof_of_hashtbl_remove_which_implies_wit_3 : hashtbl_remove_which_implies_wit_3.
Axiom proof_of_hashtbl_remove_which_implies_wit_4 : hashtbl_remove_which_implies_wit_4.
Axiom proof_of_hashtbl_free_blist_safety_wit_1 : hashtbl_free_blist_safety_wit_1.
Axiom proof_of_hashtbl_free_blist_return_wit_1 : hashtbl_free_blist_return_wit_1.
Axiom proof_of_hashtbl_free_blist_return_wit_2 : hashtbl_free_blist_return_wit_2.
Axiom proof_of_hashtbl_free_blist_partial_solve_wit_1 : hashtbl_free_blist_partial_solve_wit_1.
Axiom proof_of_hashtbl_free_blist_partial_solve_wit_2 : hashtbl_free_blist_partial_solve_wit_2.
Axiom proof_of_hashtbl_free_blist_partial_solve_wit_3 : hashtbl_free_blist_partial_solve_wit_3.
Axiom proof_of_hashtbl_free_blist_partial_solve_wit_4 : hashtbl_free_blist_partial_solve_wit_4.
Axiom proof_of_hashtbl_free_blist_which_implies_wit_1 : hashtbl_free_blist_which_implies_wit_1.
Axiom proof_of_hashtbl_clear_safety_wit_1 : hashtbl_clear_safety_wit_1.
Axiom proof_of_hashtbl_clear_safety_wit_2 : hashtbl_clear_safety_wit_2.
Axiom proof_of_hashtbl_clear_safety_wit_3 : hashtbl_clear_safety_wit_3.
Axiom proof_of_hashtbl_clear_safety_wit_4 : hashtbl_clear_safety_wit_4.
Axiom proof_of_hashtbl_clear_safety_wit_5 : hashtbl_clear_safety_wit_5.
Axiom proof_of_hashtbl_clear_safety_wit_6 : hashtbl_clear_safety_wit_6.
Axiom proof_of_hashtbl_clear_safety_wit_7 : hashtbl_clear_safety_wit_7.
Axiom proof_of_hashtbl_clear_safety_wit_8 : hashtbl_clear_safety_wit_8.
Axiom proof_of_hashtbl_clear_safety_wit_9 : hashtbl_clear_safety_wit_9.
Axiom proof_of_hashtbl_clear_safety_wit_10 : hashtbl_clear_safety_wit_10.
Axiom proof_of_hashtbl_clear_safety_wit_11 : hashtbl_clear_safety_wit_11.
Axiom proof_of_hashtbl_clear_safety_wit_12 : hashtbl_clear_safety_wit_12.
Axiom proof_of_hashtbl_clear_safety_wit_13 : hashtbl_clear_safety_wit_13.
Axiom proof_of_hashtbl_clear_entail_wit_1 : hashtbl_clear_entail_wit_1.
Axiom proof_of_hashtbl_clear_entail_wit_2 : hashtbl_clear_entail_wit_2.
Axiom proof_of_hashtbl_clear_return_wit_1 : hashtbl_clear_return_wit_1.
Axiom proof_of_hashtbl_clear_partial_solve_wit_1 : hashtbl_clear_partial_solve_wit_1.
Axiom proof_of_hashtbl_clear_partial_solve_wit_2 : hashtbl_clear_partial_solve_wit_2.
Axiom proof_of_hashtbl_clear_partial_solve_wit_3 : hashtbl_clear_partial_solve_wit_3.
Axiom proof_of_hashtbl_clear_partial_solve_wit_4 : hashtbl_clear_partial_solve_wit_4.
Axiom proof_of_hashtbl_clear_which_implies_wit_1 : hashtbl_clear_which_implies_wit_1.
Axiom proof_of_free_hashtbl_return_wit_1 : free_hashtbl_return_wit_1.
Axiom proof_of_free_hashtbl_partial_solve_wit_1 : free_hashtbl_partial_solve_wit_1.
Axiom proof_of_free_hashtbl_partial_solve_wit_2 : free_hashtbl_partial_solve_wit_2.

End VC_Correct.
