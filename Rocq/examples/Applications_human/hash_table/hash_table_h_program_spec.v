From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.hash_table Require Export hash_table_h_program.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
Module Export ProgramPredicates := hash_table_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
Definition ht_remove_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
forall {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model},
forall {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model},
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

End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
Definition ht_find_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
forall {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model},
forall {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model},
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

End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
Definition ht_add_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
forall {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model},
forall {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model},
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

End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
Definition ht_init_default_entail_key_eq_is_eq {CEnv : CNotation.CEnv} :=
forall {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model},
forall {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model},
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

End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "ht_node"], void)%ctype :=
  fun F =>
ALL (key: Z),
ALL (val: Z),
ALL (next: Z),
HoareFun ([ * struct "ht_node"], void)%ctype
  (fun node =>
  (((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> next)))
  (fun node (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "ht_node")%ctype :=
  fun F =>
HoareFun ([],  * struct "ht_node")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (UndefStructPredht_node retval )))
  F.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End ht_alloc_buckets.
Module Type Spec_Correct.
Parameter proof_of_ht_remove_default_entail_key_eq_is_eq : forall {CEnv : CNotation.CEnv}, @ht_remove.ht_remove_default_entail_key_eq_is_eq CEnv.
Parameter proof_of_ht_find_default_entail_key_eq_is_eq : forall {CEnv : CNotation.CEnv}, @ht_find.ht_find_default_entail_key_eq_is_eq CEnv.
Parameter proof_of_ht_add_default_entail_key_eq_is_eq : forall {CEnv : CNotation.CEnv}, @ht_add.ht_add_default_entail_key_eq_is_eq CEnv.
Parameter proof_of_ht_init_default_entail_key_eq_is_eq : forall {CEnv : CNotation.CEnv}, @ht_init.ht_init_default_entail_key_eq_is_eq CEnv.
End Spec_Correct.
End Specs.

Module FnPtrSpec.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.key_eq_is_eq.
End WithCEnv.
End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_find" ) ) Specs.ht_find.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_find" ) ) Specs.ht_find.key_eq_is_eq.
End WithCEnv.
End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.key_eq_is_eq.
End WithCEnv.
End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.default.
Definition key_eq_is_eq : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.key_eq_is_eq.
End WithCEnv.
End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_int_hash" ) ) Specs.ht_int_hash.default.
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_ptr_equal" ) ) Specs.ht_ptr_equal.default.
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_free_node" ) ) Specs.ht_free_node.default.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_alloc_node" ) ) Specs.ht_alloc_node.default.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_alloc_buckets" ) ) Specs.ht_alloc_buckets.default.
End WithCEnv.
End ht_alloc_buckets.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_h_program.ProgramArch.pointer_model}.
Definition ht_remove_sig : FuncSig := ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype.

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

Definition ht_add_sig : FuncSig := ([ * struct "hashtbl";  * void;  * void], void)%ctype.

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

Definition ht_init_sig : FuncSig := ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype.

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

End NamedFunctionSpecs.
