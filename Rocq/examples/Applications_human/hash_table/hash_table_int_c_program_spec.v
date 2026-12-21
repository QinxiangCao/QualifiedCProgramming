From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.hash_table Require Export hash_table_int_c_program.
Require Import SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_lib.
Module Export ProgramPredicates := hash_table_int_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module ht_int_round_trip.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End ht_int_round_trip.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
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
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.key_eq_is_eq.
End WithCEnv.
End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.key_eq_is_eq.
End WithCEnv.
End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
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
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.key_eq_is_eq.
End WithCEnv.
End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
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
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.key_eq_is_eq.
End WithCEnv.
End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void], u32)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_int_hash.default.
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], u32)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_ptr_equal.default.
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "ht_node"], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_free_node.default.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "ht_node")%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_alloc_node.default.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32],  *  * struct "ht_node")%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_alloc_buckets.default.
End WithCEnv.
End ht_alloc_buckets.
End Specs.

Module FnPtrSpec.
Module ht_int_round_trip.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_int_round_trip" ) ) Specs.ht_int_round_trip.default.
End WithCEnv.
End ht_int_round_trip.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_remove" ) ) Specs.ht_remove.int_map.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_remove.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_remove.key_eq_is_eq.
End WithCEnv.
End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_find.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_find.key_eq_is_eq.
End WithCEnv.
End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_add" ) ) Specs.ht_add.int_map.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_add.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_add.key_eq_is_eq.
End WithCEnv.
End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition int_map : Assertion :=
  func_ptr_spec ( &( "ht_init" ) ) Specs.ht_init.int_map.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_init.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_init.key_eq_is_eq.
End WithCEnv.
End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_int_hash.default.
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_ptr_equal.default.
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_free_node.default.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_alloc_node.default.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_alloc_buckets.default.
End WithCEnv.
End ht_alloc_buckets.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_int_c_program.ProgramArch.pointer_model}.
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

End NamedFunctionSpecs.
