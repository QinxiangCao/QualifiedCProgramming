From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.hash_table Require Export hash_table_c_program.
Require Import SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
Module Export ProgramPredicates := hash_table_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module ht_chain_nonnull_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "ht_node"], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (bucket: (@list (K * V))),
HoareFun ([ * struct "ht_node"], void)%ctype
  (fun node =>
  (“ (node <> 0) ”
  &&  ((@ht_chain K V) storeK storeV node bucket )))
  (fun node (_ : unit) =>
  (EX (cur_key: Z)  (cur_val: Z)  (cur_next: Z)  (cur_k: K)  (cur_v: V)  (rest_tail: (@list (K * V))) ,
  “ (bucket = ((@cons (K * V)) (((@pair K V) (cur_k) (cur_v))) (rest_tail))) ”
  &&  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "key")) # Ptr  |-> cur_key)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "val")) # Ptr  |-> cur_val)
  **  ((&(((RE_const (node) (FET_struct "ht_node"))) ->ₛ "next")) # Ptr  |-> cur_next)
  **  (storeK cur_key cur_k )
  **  (storeV cur_val cur_v )
  **  ((@ht_chain K V) storeK storeV cur_next rest_tail )))
  F.
End WithCEnv.
End ht_chain_nonnull_unfold.
Module ht_bucket_chains_split_Znth.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (_ : Inhabited (@list (K * V))),
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (ptrs: (@list Z)),
ALL (buckets: (@list (@list (K * V)))),
HoareFun ([u32], void)%ctype
  (fun idx =>
  (“ (0 <= idx) ”
  &&  “ (idx < ((@Zlength Z) (ptrs))) ”
  &&  “ (((@Zlength Z) (ptrs)) = ((@Zlength (@list (K * V))) (buckets))) ”
  &&  ((@ht_bucket_chains K V) storeK storeV ptrs buckets )))
  (fun idx (_ : unit) =>
  (((@ht_bucket_chains_except K V) storeK storeV idx ptrs buckets )
  **  ((@ht_chain K V) storeK storeV (Znth idx ptrs 0) (Znth idx buckets inhabitant) )))
  F.
End WithCEnv.
End ht_bucket_chains_split_Znth.
Module ht_store_map_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_eq: (K -> (K -> Prop))),
ALL (m: (K -> (@option V))),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (((@ht_store_map K V) storeK storeV key_eq h m )))
  (fun h (_ : unit) =>
  (EX (key_hash: (K -> Z))  (hash: Z)  (equal: Z)  (key_free: Z)  (value_free: Z)  (cap: Z)  (bucks: Z)  (ptrs: (@list Z))  (buckets: (@list (@list (K * V)))) ,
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
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
  F.
End WithCEnv.
End ht_store_map_unfold.
Module ht_specs_get_value_free_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
ALL (key_eq: (K -> (K -> Prop))),
HoareFun ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) =>
((  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) (_ : unit) =>
(orp
  (“ (value_free = 0) ”
  &&  “ forall (x : Z), forall (v : V), (entails_emp (storeV (x) (v)) ) ”
  &&  emp)
((  “ (value_free <> 0) ”
  &&  “ ((@store_exclusive V) storeV ) ”
  &&  emp
&&
(func_ptr_spec value_free (fun F_2 =>
ALL (v: V),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeV arg v )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F_2))))))
  F.
End WithCEnv.
End ht_specs_get_value_free_spec.
Module ht_specs_get_key_free_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
ALL (key_eq: (K -> (K -> Prop))),
HoareFun ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) =>
((  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) (_ : unit) =>
(orp
  (“ (key_free = 0) ”
  &&  “ forall (x : Z), forall (k : K), (entails_emp (storeK (x) (k)) ) ”
  &&  emp)
((  “ (key_free <> 0) ”
  &&  “ ((@store_exclusive K) storeK ) ”
  &&  emp
&&
(func_ptr_spec key_free (fun F_2 =>
ALL (k: K),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeK arg k )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F_2))))))
  F.
End WithCEnv.
End ht_specs_get_key_free_spec.
Module ht_free_spec_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * (fn ( * void) void)], void)%ctype
  (fun free_fn =>
((  TT && emp 
&&
((@ht_free_spec A) (storeA) (free_fn)))))
  (fun free_fn (_ : unit) =>
(orp
  (“ (free_fn = 0) ”
  &&  “ forall (x : Z), forall (a : A), (entails_emp (storeA (x) (a)) ) ”
  &&  emp)
((  “ (free_fn <> 0) ”
  &&  “ ((@store_exclusive A) storeA ) ”
  &&  emp
&&
(func_ptr_spec free_fn (fun F_2 =>
ALL (a: A),
HoareFun ([ * void], void)%ctype
  (fun arg =>
  ((storeA arg a )))
  (fun arg (_ : unit) =>
  (TT && emp ))
  F_2))))))
  F.
End WithCEnv.
End ht_free_spec_unfold.
Module ht_specs_get_equal_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
ALL (key_eq: (K -> (K -> Prop))),
HoareFun ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) =>
((  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) (_ : unit) =>
((  TT && emp 
&&
(func_ptr_spec equal (fun F_2 =>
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
  F_2)))))
  F.
End WithCEnv.
End ht_specs_get_equal_spec.
Module ht_specs_get_hash_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype :=
  fun F =>
ALL K : Type,
ALL V : Type,
ALL (storeK: (Z -> (K -> Assertion))),
ALL (storeV: (Z -> (V -> Assertion))),
ALL (key_hash: (K -> Z)),
ALL (key_eq: (K -> (K -> Prop))),
HoareFun ([ * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) =>
((  TT && emp 
&&
((@ht_specs K V) (storeK) (storeV) (key_hash) (key_eq) (hash) (equal) (key_free) (value_free)))))
  (fun '((_ as hash), ((_ as equal), ((_ as key_free), (_ as value_free)))) (_ : unit) =>
((  TT && emp 
&&
(func_ptr_spec hash (fun F_2 =>
ALL (key_k: K),
HoareFun ([ * void], u32)%ctype
  (fun arg =>
  ((storeK arg key_k )))
  (fun arg retval =>
  (“ (retval = (key_hash (key_k))) ”
  &&  “ (0 <= (key_hash (key_k))) ”
  &&  “ ((key_hash (key_k)) <= UINT_MAX) ”
  &&  (storeK arg key_k )))
  F_2)))))
  F.
End WithCEnv.
End ht_specs_get_hash_spec.
Module entails_emp_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], void)%ctype :=
  fun F =>
ALL (A: Assertion),
HoareFun ([], void)%ctype
  (fun _ =>
  (“ (entails_emp A ) ”
  &&  (A )))
  (fun _ (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End entails_emp_unfold.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_remove.key_eq_is_eq.
End WithCEnv.
End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * i32],  * void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_find.key_eq_is_eq.
End WithCEnv.
End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl";  * void;  * void], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_add.key_eq_is_eq.
End WithCEnv.
End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.default.
Definition key_eq_is_eq : naive_C_Rules.Spec ([ * struct "hashtbl"; u32;  * (fn ( * void) u32);  * (fn ( * void,  * void) u32);  * (fn ( * void) void);  * (fn ( * void) void)], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_init.key_eq_is_eq.
End WithCEnv.
End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void], u32)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_int_hash.default.
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], u32)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_ptr_equal.default.
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "ht_node"], void)%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_free_node.default.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "ht_node")%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_alloc_node.default.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32],  *  * struct "ht_node")%ctype := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.Specs.ht_alloc_buckets.default.
End WithCEnv.
End ht_alloc_buckets.
End Specs.

Module FnPtrSpec.
Module ht_chain_nonnull_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_chain_nonnull_unfold" ) ) Specs.ht_chain_nonnull_unfold.default.
End WithCEnv.
End ht_chain_nonnull_unfold.
Module ht_bucket_chains_split_Znth.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_bucket_chains_split_Znth" ) ) Specs.ht_bucket_chains_split_Znth.default.
End WithCEnv.
End ht_bucket_chains_split_Znth.
Module ht_store_map_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_store_map_unfold" ) ) Specs.ht_store_map_unfold.default.
End WithCEnv.
End ht_store_map_unfold.
Module ht_specs_get_value_free_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_specs_get_value_free_spec" ) ) Specs.ht_specs_get_value_free_spec.default.
End WithCEnv.
End ht_specs_get_value_free_spec.
Module ht_specs_get_key_free_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_specs_get_key_free_spec" ) ) Specs.ht_specs_get_key_free_spec.default.
End WithCEnv.
End ht_specs_get_key_free_spec.
Module ht_free_spec_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_free_spec_unfold" ) ) Specs.ht_free_spec_unfold.default.
End WithCEnv.
End ht_free_spec_unfold.
Module ht_specs_get_equal_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_specs_get_equal_spec" ) ) Specs.ht_specs_get_equal_spec.default.
End WithCEnv.
End ht_specs_get_equal_spec.
Module ht_specs_get_hash_spec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ht_specs_get_hash_spec" ) ) Specs.ht_specs_get_hash_spec.default.
End WithCEnv.
End ht_specs_get_hash_spec.
Module entails_emp_unfold.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "entails_emp_unfold" ) ) Specs.entails_emp_unfold.default.
End WithCEnv.
End entails_emp_unfold.
Module ht_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_remove.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_remove.key_eq_is_eq.
End WithCEnv.
End ht_remove.
Module ht_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_find.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_find.key_eq_is_eq.
End WithCEnv.
End ht_find.
Module ht_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_add.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_add.key_eq_is_eq.
End WithCEnv.
End ht_add.
Module ht_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_init.default.
Definition key_eq_is_eq : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_init.key_eq_is_eq.
End WithCEnv.
End ht_init.
Module ht_int_hash.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_int_hash.default.
End WithCEnv.
End ht_int_hash.
Module ht_ptr_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_ptr_equal.default.
End WithCEnv.
End ht_ptr_equal.
Module ht_free_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_free_node.default.
End WithCEnv.
End ht_free_node.
Module ht_alloc_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_alloc_node.default.
End WithCEnv.
End ht_alloc_node.
Module ht_alloc_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec.FnPtrSpec.ht_alloc_buckets.default.
End WithCEnv.
End ht_alloc_buckets.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hash_table_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutht_node : @RecordLayoutht_node CEnv hash_table_c_program.ProgramArch.pointer_model}.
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
