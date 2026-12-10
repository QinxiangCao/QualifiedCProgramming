From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_def.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_lib.
Local Open Scope sac.

Module Specs.
Module ht_int_round_trip.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"; u32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([ * struct "hashtbl"; u32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as key), ((_ as input_value), (_ as removed))))) =>
  (“ (0 < capacity) ”
  &&  “ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= input_value) ”
  &&  “ (input_value <= INT_MAX) ”
  &&  (UndefStructPredhashtbl h )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as capacity), ((_ as key), ((_ as input_value), (_ as removed))))) retval =>
  (“ (retval = input_value) ”
  &&  (ht_int_map h (@empty_mapping Z Z) )
  **  ((removed) # Int  |-> 1)))
  F.
End ht_int_round_trip.
Module ht_remove.
Definition int_map : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype :=
  fun F =>
ALL (m: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  (ht_int_map h m )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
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
  F.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
(orp
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV retval v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))))
  F.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
(orp
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) (@eq K) k m new_m ) ”
  &&  (storeV retval v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h new_m ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
  F.
End ht_remove.
Module ht_find.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as valid))) =>
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as valid))) retval =>
(orp
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV retval v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV key_eq h m k retval ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))))
  F.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as valid))) =>
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as valid))) retval =>
(orp
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV retval v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV (@eq K) h m k retval ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
  F.
End ht_find.
Module ht_add.
Definition int_map : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype :=
  fun F =>
ALL (m: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= val) ”
  &&  “ (val <= INT_MAX) ”
  &&  (ht_int_map h m )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (Z -> (@option Z))) ,
  “ ((@map_insert Z Z) (@eq Z) key val m new_m ) ”
  &&  (ht_int_map h new_m )))
  F.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
ALL (v: V),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  (storeV val v )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )))
  F.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
ALL (v: V),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  (storeV val v )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) (@eq K) k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h new_m )))
  F.
End ht_add.
Module ht_init.
Definition int_map : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  “ (key_free = 0) ”
  &&  “ (value_free = 0) ”
  &&  “ (hash = ( &( "ht_int_hash" ) )) ”
  &&  “ (equal = ( &( "ht_ptr_equal" ) )) ”
  &&  (UndefStructPredhashtbl h )
&&
((func_ptr_spec ( &( "ht_ptr_equal" ) ) (fun F_2 =>
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  (TT && emp ))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (lhs = rhs) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (lhs <> rhs) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F_2))
&&
(func_ptr_spec ( &( "ht_int_hash" ) ) (fun F_2 =>
HoareFun ([ * void], u32)%ctype
  (fun key =>
  (“ (key <= INT64_MAX) ”
  &&  “ (key >= INT64_MIN) ”
  &&  emp))
  (fun key retval =>
  (“ (retval = (Z.lxor (unsigned_last_nbits (key) (32)) (Z.shiftr (unsigned_last_nbits (key) (64)) 32))) ”
  &&  emp))
  F_2))))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  ((ht_int_map h (@empty_mapping Z Z) )))
  F.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (key_hash: (K -> Z)),
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  (((@ht_store_map K V) storeK storeV key_eq h (@empty_mapping K V) )))
  F.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) ((@eq K)) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h (@empty_mapping K V) )))
  F.
End ht_init.
Module ht_int_hash.
Definition default : naive_C_Rules.Spec ([ * void], u32)%ctype :=
  fun F =>
HoareFun ([ * void], u32)%ctype
  (fun key =>
  (“ (key <= INT64_MAX) ”
  &&  “ (key >= INT64_MIN) ”
  &&  emp))
  (fun key retval =>
  (“ (retval = (Z.lxor (unsigned_last_nbits (key) (32)) (Z.shiftr (unsigned_last_nbits (key) (64)) 32))) ”
  &&  emp))
  F.
End ht_int_hash.
Module ht_ptr_equal.
Definition default : naive_C_Rules.Spec ([ * void;  * void], u32)%ctype :=
  fun F =>
HoareFun ([ * void;  * void], u32)%ctype
  (fun '((_ as lhs), (_ as rhs)) =>
  (TT && emp ))
  (fun '((_ as lhs), (_ as rhs)) retval =>
(orp
  (“ (lhs = rhs) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (lhs <> rhs) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End ht_ptr_equal.
Module ht_free_node.
Definition default : naive_C_Rules.Spec ([ * struct "ht_node"], void)%ctype :=
  fun F =>
ALL (key: Z),
ALL (val: Z),
ALL (next: Z),
HoareFun ([ * struct "ht_node"], void)%ctype
  (fun node =>
  (((&((node)  # "ht_node" ->ₛ "key")) # Ptr  |-> key)
  **  ((&((node)  # "ht_node" ->ₛ "val")) # Ptr  |-> val)
  **  ((&((node)  # "ht_node" ->ₛ "next")) # Ptr  |-> next)))
  (fun node (_ : unit) =>
  (TT && emp ))
  F.
End ht_free_node.
Module ht_alloc_node.
Definition default : naive_C_Rules.Spec ([],  * struct "ht_node")%ctype :=
  fun F =>
HoareFun ([],  * struct "ht_node")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (UndefStructPredht_node retval )))
  F.
End ht_alloc_node.
Module ht_alloc_buckets.
Definition default : naive_C_Rules.Spec ([u32],  *  * struct "ht_node")%ctype :=
  fun F =>
HoareFun ([u32],  *  * struct "ht_node")%ctype
  (fun capacity =>
  (“ (0 < capacity) ”
  &&  emp))
  (fun capacity retval =>
  (“ (retval <> 0) ”
  &&  (PtrArray.full retval capacity (zeros (capacity)) )))
  F.
End ht_alloc_buckets.
End Specs.

Module FnPtrSpec.
Module ht_int_round_trip.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_int_round_trip" ) ) Specs.ht_int_round_trip.default.
End ht_int_round_trip.
Module ht_remove.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.int_map.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.key_eq_is_eq.
End ht_remove.
Module ht_find.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_find" ) ) Specs.ht_find.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_find" ) ) Specs.ht_find.key_eq_is_eq.
End ht_find.
Module ht_add.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.int_map.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.key_eq_is_eq.
End ht_add.
Module ht_init.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.int_map.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.key_eq_is_eq.
End ht_init.
Module ht_int_hash.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_int_hash" ) ) Specs.ht_int_hash.default.
End ht_int_hash.
Module ht_ptr_equal.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_ptr_equal" ) ) Specs.ht_ptr_equal.default.
End ht_ptr_equal.
Module ht_free_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_free_node" ) ) Specs.ht_free_node.default.
End ht_free_node.
Module ht_alloc_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_alloc_node" ) ) Specs.ht_alloc_node.default.
End ht_alloc_node.
Module ht_alloc_buckets.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_alloc_buckets" ) ) Specs.ht_alloc_buckets.default.
End ht_alloc_buckets.
End FnPtrSpec.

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

(* Shallow FunAssertion specs for ht_remove. *)
Definition ht_remove_sig : FuncSig := ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype.

Definition ht_remove_int_map : naive_C_Rules.Spec ht_remove_sig :=
  fun F =>
ALL (m: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  (ht_int_map h m )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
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
  F.

Definition ht_remove_default : naive_C_Rules.Spec ht_remove_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
(orp
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) key_eq k m new_m ) ”
  &&  (storeV retval v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h new_m ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))))
  F.

Definition ht_remove_key_eq_is_eq : naive_C_Rules.Spec ht_remove_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
(orp
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) (@eq K) k m new_m ) ”
  &&  (storeV retval v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h new_m ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
  F.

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

Definition ht_remove_default_entail_key_eq_is_eq :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (removed: Z) ,
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((removed) # Int  |->_))
|--
EX (K_2: Type) (V_2: Type) (storeK_2: (Z -> (K_2 -> Assertion))) (storeV_2: (Z -> (V_2 -> Assertion))) (key_eq: (K_2 -> (K_2 -> Prop))) (m_2: (K_2 -> (@option V_2))) (k_2: K_2) ,
  (((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h m_2 )
  **  (storeK_2 key k_2 )
  **  ((removed) # Int  |->_))
  **
  (ALL (retval: Z),
(orp
  (EX (v_2: V_2)  (new_m_2: (K_2 -> (@option V_2))) ,
  “ ((m_2 (k_2)) = ((@Some V_2) (v_2))) ”
  &&  “ ((@map_remove K_2 V_2) key_eq k_2 m_2 new_m_2 ) ”
  &&  (storeV_2 retval v_2 )
  **  ((removed) # Int  |-> 1)
  **  (storeK_2 key k_2 )
  **  ((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h new_m_2 ))
  (“ ((m_2 (k_2)) = (@None V_2)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK_2 key k_2 )
  **  ((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h m_2 )))
  -*
(orp
  (EX (v: V)  (new_m: (K -> (@option V))) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  “ ((@map_remove K V) (@eq K) k m new_m ) ”
  &&  (storeV retval v )
  **  ((removed) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h new_m ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((removed) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
.

(* Shallow FunAssertion specs for ht_find. *)
Definition ht_find_sig : FuncSig := ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype.

Definition ht_find_default : naive_C_Rules.Spec ht_find_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as valid))) =>
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as valid))) retval =>
(orp
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV retval v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV key_eq h m k retval ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV key_eq h m ))))
  F.

Definition ht_find_key_eq_is_eq : naive_C_Rules.Spec ht_find_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
HoareFun ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype
  (fun '((_ as h), ((_ as key), (_ as valid))) =>
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as valid))) retval =>
(orp
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV retval v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV (@eq K) h m k retval ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
  F.

Definition ht_find_default_entail_key_eq_is_eq :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (h: Z) (key: Z) (valid: Z) ,
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  ((valid) # Int  |->_))
|--
EX (K_2: Type) (V_2: Type) (storeK_2: (Z -> (K_2 -> Assertion))) (storeV_2: (Z -> (V_2 -> Assertion))) (key_eq: (K_2 -> (K_2 -> Prop))) (m_2: (K_2 -> (@option V_2))) (k_2: K_2) ,
  (“ (valid <> 0) ”
  &&  ((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h m_2 )
  **  (storeK_2 key k_2 )
  **  ((valid) # Int  |->_))
  **
  (ALL (retval: Z),
(orp
  (EX (v_2: V_2) ,
  “ ((m_2 (k_2)) = ((@Some V_2) (v_2))) ”
  &&  (storeV_2 retval v_2 )
  **  ((valid) # Int  |-> 1)
  **  (storeK_2 key k_2 )
  **  ((@ht_store_map_value_hole K_2 V_2) storeK_2 storeV_2 key_eq h m_2 k_2 retval ))
  (“ ((m_2 (k_2)) = (@None V_2)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK_2 key k_2 )
  **  ((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h m_2 )))
  -*
(orp
  (EX (v: V) ,
  “ ((m (k)) = ((@Some V) (v))) ”
  &&  (storeV retval v )
  **  ((valid) # Int  |-> 1)
  **  (storeK key k )
  **  ((@ht_store_map_value_hole K V) storeK storeV (@eq K) h m k retval ))
  (“ ((m (k)) = (@None V)) ”
  &&  “ (retval = 0) ”
  &&  ((valid) # Int  |-> 0)
  **  (storeK key k )
  **  ((@ht_store_map K V) storeK storeV (@eq K) h m ))))
.

(* Shallow FunAssertion specs for ht_add. *)
Definition ht_add_sig : FuncSig := ([ * struct "hashtbl";  * void;  * void], void)%ctype.

Definition ht_add_int_map : naive_C_Rules.Spec ht_add_sig :=
  fun F =>
ALL (m: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (“ (INT_MIN <= key) ”
  &&  “ (key <= INT_MAX) ”
  &&  “ (INT_MIN <= val) ”
  &&  “ (val <= INT_MAX) ”
  &&  (ht_int_map h m )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (Z -> (@option Z))) ,
  “ ((@map_insert Z Z) (@eq Z) key val m new_m ) ”
  &&  (ht_int_map h new_m )))
  F.

Definition ht_add_default : naive_C_Rules.Spec ht_add_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
ALL (k: K),
ALL (v: V),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (((@ht_store_map K V) storeK storeV key_eq h m )
  **  (storeK key k )
  **  (storeV val v )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) key_eq k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV key_eq h new_m )))
  F.

Definition ht_add_key_eq_is_eq : naive_C_Rules.Spec ht_add_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (m: (K -> (@option V))),
ALL (k: K),
ALL (v: V),
HoareFun ([ * struct "hashtbl";  * void;  * void], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  (storeV val v )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) (@eq K) k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h new_m )))
  F.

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

Definition ht_add_default_entail_key_eq_is_eq :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (m: (K -> (@option V))) (k: K) (v: V) (h: Z) (key: Z) (val: Z) ,
  (((@ht_store_map K V) storeK storeV (@eq K) h m )
  **  (storeK key k )
  **  (storeV val v ))
|--
EX (K_2: Type) (V_2: Type) (storeK_2: (Z -> (K_2 -> Assertion))) (storeV_2: (Z -> (V_2 -> Assertion))) (key_eq: (K_2 -> (K_2 -> Prop))) (m_2: (K_2 -> (@option V_2))) (k_2: K_2) (v_2: V_2) ,
  (((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h m_2 )
  **  (storeK_2 key k_2 )
  **  (storeV_2 val v_2 ))
  **
  (  (EX (new_m_2: (K_2 -> (@option V_2))) ,
  “ ((@map_insert K_2 V_2) key_eq k_2 v_2 m_2 new_m_2 ) ”
  &&  ((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h new_m_2 ))
  -*
  (EX (new_m: (K -> (@option V))) ,
  “ ((@map_insert K V) (@eq K) k v m new_m ) ”
  &&  ((@ht_store_map K V) storeK storeV (@eq K) h new_m )))
.

(* Shallow FunAssertion specs for ht_init. *)
Definition ht_init_sig : FuncSig := ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype.

Definition ht_init_int_map : naive_C_Rules.Spec ht_init_sig :=
  fun F =>
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  “ (key_free = 0) ”
  &&  “ (value_free = 0) ”
  &&  “ (hash = ( &( "ht_int_hash" ) )) ”
  &&  “ (equal = ( &( "ht_ptr_equal" ) )) ”
  &&  (UndefStructPredhashtbl h )
&&
((FnPtrSpec.ht_ptr_equal.default)
&&
(FnPtrSpec.ht_int_hash.default)))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  ((ht_int_map h (@empty_mapping Z Z) )))
  F.

Definition ht_init_default : naive_C_Rules.Spec ht_init_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (key_hash: (K -> Z)),
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  “ ((@key_eq_equiv K) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K) key_eq key_hash ) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) (key_eq) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  (((@ht_store_map K V) storeK storeV key_eq h (@empty_mapping K V) )))
  F.

Definition ht_init_key_eq_is_eq : naive_C_Rules.Spec ht_init_sig :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
HoareFun ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) =>
((  “ (0 < capacity) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V) (storeV) (value_free))
&&
(((@ht_free_spec K) (storeK) (key_free))
&&
(((@ht_equal_spec K) (storeK) ((@eq K)) (equal))
&&
((@ht_hash_spec K) (storeK) (key_hash) (hash))))))))
  (fun '((_ as h), ((_ as capacity), ((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))))) (_ : unit) =>
  (((@ht_store_map K V) storeK storeV (@eq K) h (@empty_mapping K V) )))
  F.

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

Definition ht_init_default_entail_key_eq_is_eq :=
forall (K: Type) (V: Type) (storeK: (Z -> (K -> Assertion))) (storeV: (Z -> (V -> Assertion))) (key_hash: (K -> Z)) (h: Z) (capacity: Z) (hash: Z) (equal: Z) (key_free: Z) (value_free: Z) ,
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
|--
EX (K_2: Type) (V_2: Type) (storeK_2: (Z -> (K_2 -> Assertion))) (storeV_2: (Z -> (V_2 -> Assertion))) (key_eq: (K_2 -> (K_2 -> Prop))) (key_hash_2: (K_2 -> Z)) ,
((  “ (0 < capacity) ”
  &&  “ ((@key_eq_equiv K_2) key_eq ) ”
  &&  “ ((@key_eq_hash_compatible K_2) key_eq key_hash_2 ) ”
  &&  (UndefStructPredhashtbl h )
&&
(((@ht_free_spec V_2) (storeV_2) (value_free))
&&
(((@ht_free_spec K_2) (storeK_2) (key_free))
&&
(((@ht_equal_spec K_2) (storeK_2) (key_eq) (equal))
&&
((@ht_hash_spec K_2) (storeK_2) (key_hash_2) (hash)))))))
  **
  (  (((@ht_store_map K_2 V_2) storeK_2 storeV_2 key_eq h (@empty_mapping K_2 V_2) ))
  -*
  (((@ht_store_map K V) storeK storeV (@eq K) h (@empty_mapping K V) )))
.

Module Type VC_Correct.


Axiom proof_of_ht_int_round_trip_safety_wit_1 : ht_int_round_trip_safety_wit_1.
Axiom proof_of_ht_int_round_trip_safety_wit_2 : ht_int_round_trip_safety_wit_2.
Axiom proof_of_ht_int_round_trip_return_wit_1 : ht_int_round_trip_return_wit_1.
Axiom proof_of_ht_int_round_trip_return_wit_2 : ht_int_round_trip_return_wit_2.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_1 : ht_int_round_trip_partial_solve_wit_1.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_2 : ht_int_round_trip_partial_solve_wit_2.
Axiom proof_of_ht_int_round_trip_partial_solve_wit_3 : ht_int_round_trip_partial_solve_wit_3.
Axiom proof_of_ht_remove_key_eq_is_eq_entail_int_map : ht_remove_key_eq_is_eq_entail_int_map.
Axiom proof_of_ht_remove_default_entail_key_eq_is_eq : ht_remove_default_entail_key_eq_is_eq.
Axiom proof_of_ht_find_default_entail_key_eq_is_eq : ht_find_default_entail_key_eq_is_eq.
Axiom proof_of_ht_add_key_eq_is_eq_entail_int_map : ht_add_key_eq_is_eq_entail_int_map.
Axiom proof_of_ht_add_default_entail_key_eq_is_eq : ht_add_default_entail_key_eq_is_eq.
Axiom proof_of_ht_init_key_eq_is_eq_entail_int_map : ht_init_key_eq_is_eq_entail_int_map.
Axiom proof_of_ht_init_default_entail_key_eq_is_eq : ht_init_default_entail_key_eq_is_eq.

End VC_Correct.
