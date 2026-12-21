From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_c_program_spec.
Import hash_table_int_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_lib.
Local Open Scope sac_scope.

(*----- Function ht_int_round_trip -----*)

Definition ht_int_round_trip_safety_wit_1 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z)  (PreH1 : (0 < capacity)) (PreH2 : (INT_MIN <= key)) (PreH3 : (key <= INT_MAX)) (PreH4 : (INT_MIN <= input_value)) (PreH5 : (input_value <= INT_MAX)),
  ((( &( "key_slot" ) )) # Ptr  |-> key)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "capacity" ) )) # UInt  |-> capacity)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "input_value" ) )) # Int  |-> input_value)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  (UndefStructPredhashtbl h )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_int_round_trip_safety_wit_2 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z)  (PreH1 : (0 < capacity)) (PreH2 : (INT_MIN <= key)) (PreH3 : (key <= INT_MAX)) (PreH4 : (INT_MIN <= input_value)) (PreH5 : (input_value <= INT_MAX)),
  ((( &( "key_slot" ) )) # Ptr  |-> key)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "capacity" ) )) # UInt  |-> capacity)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "input_value" ) )) # Int  |-> input_value)
  **  ((( &( "removed" ) )) # Ptr  |-> removed)
  **  (UndefStructPredhashtbl h )
  **  ((removed) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ht_int_round_trip_return_wit_1 :=
(
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z) (new_m: (Z -> (@option Z))) (retval: Z) (v: Z) (new_m_2: (Z -> (@option Z)))  (PreH1 : ((new_m (key)) = ((@Some Z) (v)))) (PreH2 : ((@map_remove Z Z) (@eq Z) key new_m new_m_2 )) (PreH3 : (retval = v)) (PreH4 : (INT_MIN <= v)) (PreH5 : (v <= INT_MAX)) (PreH6 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH7 : (0 < capacity)) (PreH8 : (INT_MIN <= key)) (PreH9 : (key <= INT_MAX)) (PreH10 : (INT_MIN <= input_value)) (PreH11 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m_2 )
  **  ((removed) # Int  |-> 1)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ ((signed_last_nbits (retval) (32)) = input_value) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
  **  ((removed) # Int  |-> 1)
) \/
(
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z) (v: Z) (new_m_2: (Z -> (@option Z)))  (PreH1 : ((new_m (key)) = ((@Some Z) (v)))) (PreH2 : ((@map_remove Z Z) (@eq Z) key new_m new_m_2 )) (PreH3 : (retval = v)) (PreH4 : (INT_MIN <= v)) (PreH5 : (v <= INT_MAX)) (PreH6 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH7 : (0 < capacity)) (PreH8 : (INT_MIN <= key)) (PreH9 : (key <= INT_MAX)) (PreH10 : (INT_MIN <= input_value)) (PreH11 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m_2 )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ ((signed_last_nbits (retval) (32)) = input_value) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
).

Definition ht_int_round_trip_return_wit_1_split_goal_1 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z) (v: Z) (new_m_2: (Z -> (@option Z)))  (PreH1 : ((new_m (key)) = ((@Some Z) (v)))) (PreH2 : ((@map_remove Z Z) (@eq Z) key new_m new_m_2 )) (PreH3 : (retval = v)) (PreH4 : (INT_MIN <= v)) (PreH5 : (v <= INT_MAX)) (PreH6 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH7 : (0 < capacity)) (PreH8 : (INT_MIN <= key)) (PreH9 : (key <= INT_MAX)) (PreH10 : (INT_MIN <= input_value)) (PreH11 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m_2 )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ ((signed_last_nbits (retval) (32)) = input_value) ”
.

Definition ht_int_round_trip_return_wit_1_split_goal_spatial :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z) (v: Z) (new_m_2: (Z -> (@option Z)))  (PreH1 : ((new_m (key)) = ((@Some Z) (v)))) (PreH2 : ((@map_remove Z Z) (@eq Z) key new_m new_m_2 )) (PreH3 : (retval = v)) (PreH4 : (INT_MIN <= v)) (PreH5 : (v <= INT_MAX)) (PreH6 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH7 : (0 < capacity)) (PreH8 : (INT_MIN <= key)) (PreH9 : (key <= INT_MAX)) (PreH10 : (INT_MIN <= input_value)) (PreH11 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m_2 )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  (ht_int_map h (@empty_mapping Z Z) )
.

Definition ht_int_round_trip_return_wit_2 :=
(
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z) (new_m: (Z -> (@option Z))) (retval: Z)  (PreH1 : ((new_m (key)) = (@None Z))) (PreH2 : (retval = 0)) (PreH3 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH4 : (0 < capacity)) (PreH5 : (INT_MIN <= key)) (PreH6 : (key <= INT_MAX)) (PreH7 : (INT_MIN <= input_value)) (PreH8 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
  **  ((removed) # Int  |-> 0)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ (retval = input_value) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
  **  ((removed) # Int  |-> 1)
) \/
(
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z)  (PreH1 : ((new_m (key)) = (@None Z))) (PreH2 : (retval = 0)) (PreH3 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH4 : (0 < capacity)) (PreH5 : (INT_MIN <= key)) (PreH6 : (key <= INT_MAX)) (PreH7 : (INT_MIN <= input_value)) (PreH8 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ (0 = 1) ”
  &&  “ (retval = input_value) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
).

Definition ht_int_round_trip_return_wit_2_split_goal_1 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z)  (PreH1 : ((new_m (key)) = (@None Z))) (PreH2 : (retval = 0)) (PreH3 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH4 : (0 < capacity)) (PreH5 : (INT_MIN <= key)) (PreH6 : (key <= INT_MAX)) (PreH7 : (INT_MIN <= input_value)) (PreH8 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ (0 = 1) ”
.

Definition ht_int_round_trip_return_wit_2_split_goal_2 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z)  (PreH1 : ((new_m (key)) = (@None Z))) (PreH2 : (retval = 0)) (PreH3 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH4 : (0 < capacity)) (PreH5 : (INT_MIN <= key)) (PreH6 : (key <= INT_MAX)) (PreH7 : (INT_MIN <= input_value)) (PreH8 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  “ (retval = input_value) ”
.

Definition ht_int_round_trip_return_wit_2_split_goal_spatial :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (new_m: (Z -> (@option Z))) (retval: Z)  (PreH1 : ((new_m (key)) = (@None Z))) (PreH2 : (retval = 0)) (PreH3 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH4 : (0 < capacity)) (PreH5 : (INT_MIN <= key)) (PreH6 : (key <= INT_MAX)) (PreH7 : (INT_MIN <= input_value)) (PreH8 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
  (ht_int_map h (@empty_mapping Z Z) )
.

Definition ht_int_round_trip_partial_solve_wit_1 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z)  (PreH1 : (0 < capacity)) (PreH2 : (INT_MIN <= key)) (PreH3 : (key <= INT_MAX)) (PreH4 : (INT_MIN <= input_value)) (PreH5 : (input_value <= INT_MAX)),
(  (UndefStructPredhashtbl h )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
(  “ (0 < capacity) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (( &( "ht_int_hash" ) ) = ( &( "ht_int_hash" ) )) ”
  &&  “ (( &( "ht_ptr_equal" ) ) = ( &( "ht_ptr_equal" ) )) ”
  &&  “ (0 < capacity) ”
  &&  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= input_value) ”
  &&  “ (input_value <= INT_MAX) ”
  &&  (UndefStructPredhashtbl h )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
((FnPtrSpec.ht_int_hash.default)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))))
.

Definition ht_int_round_trip_partial_solve_wit_2 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z)  (PreH1 : (0 < capacity)) (PreH2 : (INT_MIN <= key)) (PreH3 : (key <= INT_MAX)) (PreH4 : (INT_MIN <= input_value)) (PreH5 : (input_value <= INT_MAX)),
(  (ht_int_map h (@empty_mapping Z Z) )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
(  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= input_value) ”
  &&  “ (input_value <= INT_MAX) ”
  &&  “ (0 < capacity) ”
  &&  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= input_value) ”
  &&  “ (input_value <= INT_MAX) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
.

Definition ht_int_round_trip_partial_solve_wit_3 :=
forall (h: Z) (capacity: Z) (key: Z) (input_value: Z) (removed: Z) (new_m: (Z -> (@option Z)))  (PreH1 : ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m )) (PreH2 : (0 < capacity)) (PreH3 : (INT_MIN <= key)) (PreH4 : (key <= INT_MAX)) (PreH5 : (INT_MIN <= input_value)) (PreH6 : (input_value <= INT_MAX)),
(  (ht_int_map h new_m )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
|--
(  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ ((@map_insert Z Z) (@eq Z) key input_value (@empty_mapping Z Z) new_m ) ”
  &&  “ (0 < capacity) ”
  &&  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= input_value) ”
  &&  “ (input_value <= INT_MAX) ”
  &&  (ht_int_map h new_m )
  **  ((removed) # Int  |->_)
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))
.

Definition ht_remove_key_eq_is_eq_entail_int_map :=
forall (m: (Z -> (@option Z))) (h: Z) (key: Z) (removed: Z) ,
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  (ht_int_map h m )
  **  ((removed) # Int  |->_))
|--
EX (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m_2: (K -> (@option V))) (k: K) ,
  (((@ht_store_map K V) storeK storeV (@eq K) h m_2 )
  **  (storeK key k )
  **  ((removed) # Int  |->_))
  **
  (ALL (retval: Z),
(orp
  (EX (v_2: V)  (new_m_2: (K -> (@option V))) ,
  “ ((m_2 (k)) = ((@Some V) (v_2))) ”
  &&  “ ((@map_remove K V) (@eq K) k m_2 new_m_2 ) ”
  &&  (storeV retval v_2 )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h new_m_2 ))
  (“ ((m_2 (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m_2 )))
  -*
(orp
  (EX (v: Z)  (new_m: (Z -> (@option Z))) ,
  “ ((m (key)) = ((@Some Z) (v))) ”
  &&  “ ((@map_remove Z Z) (@eq Z) key m new_m ) ”
  &&  “ (retval = v) ”
  &&  “ (INT_MIN <= v) ”
  &&  “ (v <= INT_MAX) ”
  &&  (ht_int_map h new_m )
  **  ((removed) # Int  |-> 1))
  (“ ((m (key)) = (@None Z)) ”
  &&  “ (retval = 0) ”
  &&  (ht_int_map h m )
  **  ((removed) # Int  |-> 0))))
.

Definition ht_remove_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.ht_remove_default_entail_key_eq_is_eq CEnv.

Definition ht_find_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.ht_find_default_entail_key_eq_is_eq CEnv.

Definition ht_add_key_eq_is_eq_entail_int_map :=
forall (m: (Z -> (@option Z))) (h: Z) (key: Z) (val: Z) ,
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= val) ”
  &&  “ (val <= INT_MAX) ”
  &&  (ht_int_map h m ))
|--
EX (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m_2: (K -> (@option V))) (k: K) (v: V) ,
  (((@ht_store_map K V) storeK storeV (@eq K) h m_2 )
  **  (storeK key k )
  **  (storeV val v ))
  **
  (  (EX (new_m_2: (K -> (@option V))) ,
  “ ((@map_insert K V) (@eq K) k v m_2 new_m_2 ) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h new_m_2 ))
  -*
  (EX (new_m: (Z -> (@option Z))) ,
  “ ((@map_insert Z Z) (@eq Z) key val m new_m ) ”
  &&  (ht_int_map h new_m )))
.

Definition ht_add_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.ht_add_default_entail_key_eq_is_eq CEnv.

Definition ht_init_key_eq_is_eq_entail_int_map :=
forall (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
((  “ (0 < capacity) ”
  &&  “ (key_free = 0) ”
  &&  “ (value_free = 0) ”
  &&  “ (hash = ( &( "ht_int_hash" ) )) ”
  &&  “ (equal = ( &( "ht_ptr_equal" ) )) ”
  &&  (UndefStructPredhashtbl h )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default))))
|--
EX (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) ,
((  “ (0 < capacity) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) ((@eq K)) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash)))))))
  **
  (  (((@ht_store_map K V) storeK storeV (@eq K) h (@empty_mapping K V) ))
  -*
  ((ht_int_map h (@empty_mapping Z Z) )))
.

Definition ht_init_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.ht_init_default_entail_key_eq_is_eq CEnv.

Module Type VC_Correct.

Include SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.Spec_Correct.

Axiom proof_of_ht_int_round_trip_safety_wit_1 : ht_int_round_trip_safety_wit_1.
Axiom proof_of_ht_int_round_trip_safety_wit_2 : ht_int_round_trip_safety_wit_2.
Axiom proof_of_ht_int_round_trip_return_wit_1 : ht_int_round_trip_return_wit_1.
Axiom proof_of_ht_int_round_trip_return_wit_2 : ht_int_round_trip_return_wit_2.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_1 : ht_int_round_trip_partial_solve_wit_1.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_2 : ht_int_round_trip_partial_solve_wit_2.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_3 : ht_int_round_trip_partial_solve_wit_3.
Axiom proof_of_ht_remove_key_eq_is_eq_entail_int_map : ht_remove_key_eq_is_eq_entail_int_map.
Axiom proof_of_ht_add_key_eq_is_eq_entail_int_map : ht_add_key_eq_is_eq_entail_int_map.
Axiom proof_of_ht_init_key_eq_is_eq_entail_int_map : ht_init_key_eq_is_eq_entail_int_map.

End VC_Correct.
