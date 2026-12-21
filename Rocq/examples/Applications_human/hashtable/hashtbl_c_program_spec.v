From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.hashtable Require Export hashtbl_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_lib.
Module Export ProgramPredicates := hashtbl_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module hashtbl_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (“ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )))
  (fun h (_ : unit) =>
  (EX (m1_node: ((@list Z) -> (@option Z)))  (l: (@list Z))  (m_rem: ((@list Z) -> (@option Z)))  (list_head: Z) ,
  “ (node_value_map m1_node m1 ) ”
  &&  “ (remaining_after_bucket_index m1_node m_rem 211 ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  (dll list_head 0 l )
  **  ((@store_map (@list Z) Z) store_name m_rem )
  **  ((@store_map Z Z) store_uint m2 )))
  F.
End WithCEnv.
End hashtbl_clear.
Module hashtbl_free_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "blist"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (ks: (@list (@list Z))),
HoareFun ([ * struct "blist"], void)%ctype
  (fun bl =>
  (“ (key_list_for_addrs m1 l ks ) ”
  &&  (sll bl l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )))
  (fun bl (_ : unit) =>
  (((@store_map (@list Z) Z) store_name (KP.remove_keys (m1) (ks)) )
  **  ((@store_map Z Z) store_uint m2 )))
  F.
End WithCEnv.
End hashtbl_free_blist.
Module init_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL (bucks_ph: Z),
ALL (top_ph: Z),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)))
  (fun h (_ : unit) =>
  ((store_hash_skeleton h (@empty_map (@list Z) Z) )))
  F.
End WithCEnv.
End init_hashtbl.
Module create_bucks.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL (bucks_random: Z),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_random)))
  (fun h (_ : unit) =>
  (EX (bucks_base: Z) ,
  “ (bucket_cells_nonnull bucks_base ) ”
  &&  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_base)
  **  (PtrArray.full bucks_base 211 (zeros (211)) )))
  F.
End WithCEnv.
End create_bucks.
Module free_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (k: (@list Z)),
HoareFun ([ * i8], void)%ctype
  (fun key =>
  (((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key)))
  (fun key (_ : unit) =>
  (((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )))
  F.
End WithCEnv.
End free_string.
Module string_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (k1_list: (@list Z)),
ALL (k2_list: (@list Z)),
HoareFun ([ * i8;  * i8], i32)%ctype
  (fun '((_ as k1), (_ as k2)) =>
  ((store_string k1 k1_list )
  **  (store_string k2 k2_list )))
  (fun '((_ as k1), (_ as k2)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (k1_list <> k2_list) ”
  &&  (store_string k1 k1_list )
  **  (store_string k2 k2_list ))
  (“ (retval = 1) ”
  &&  “ (k1_list = k2_list) ”
  &&  (store_string k1 k1_list )
  **  (store_string k2 k2_list ))))
  F.
End WithCEnv.
End string_equal.
Module hash_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8], u32)%ctype :=
  fun F =>
ALL (k: (@list Z)),
HoareFun ([ * i8], u32)%ctype
  (fun key =>
  ((store_string key k )))
  (fun key retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (retval = (hash_string_k (k))) ”
  &&  (store_string key k )))
  F.
End WithCEnv.
End hash_string.
Module free_hashtbl_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (list_head: Z),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> 0)
  **  ((&(((RE_const (h) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> 0)
  **  (dll list_head 0 l )
  **  ((@store_map (@list Z) Z) store_name m1 )
  **  ((@store_map Z Z) store_uint m2 )))
  (fun h (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_hashtbl_struct.
Module free_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "blist"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "blist"], void)%ctype
  (fun b =>
  (((&(((RE_const (b) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |->_)))
  (fun b (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_blist.
Module free_blist_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "blist"], void)%ctype :=
  fun F =>
ALL (lh: (@list Z)),
HoareFun ([ *  * struct "blist"], void)%ctype
  (fun i =>
  ((PtrArray.full i 211 lh )))
  (fun i (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_blist_array.
Module malloc_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "blist")%ctype :=
  fun F =>
HoareFun ([],  * struct "blist")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  “ (&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "next") <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> 0)))
  F.
End WithCEnv.
End malloc_blist.
Module malloc_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "hashtbl")%ctype :=
  fun F =>
HoareFun ([],  * struct "hashtbl")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (bucks_ph: Z)  (top_ph: Z) ,
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "bucks")) # Ptr  |-> bucks_ph)
  **  ((&(((RE_const (retval) (FET_struct "hashtbl"))) ->ₛ "top")) # Ptr  |-> top_ph)))
  F.
End WithCEnv.
End malloc_hashtbl.
Module malloc_blist_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  *  * struct "blist")%ctype :=
  fun F =>
HoareFun ([],  *  * struct "blist")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (content: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (bucket_cells_nonnull retval ) ”
  &&  (PtrArray.full retval 211 content )))
  F.
End WithCEnv.
End malloc_blist_array.
Module free_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl"], void)%ctype :=
  fun F =>
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
HoareFun ([ * struct "hashtbl"], void)%ctype
  (fun h =>
  (“ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )))
  (fun h (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_hashtbl.
Module hashtbl_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * i8;  * i32], u32)%ctype :=
  fun F =>
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (k: (@list Z)),
HoareFun ([ * struct "hashtbl";  * i8;  * i32], u32)%ctype
  (fun '((_ as h), ((_ as key), (_ as removed))) =>
  (“ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((removed) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as removed))) retval =>
(orp
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (retval = 0) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 0)
  **  ((@store_map Z Z) store_uint m2 ))
  (EX (p: Z)  (v: Z)  (key0: Z)  (p_up: Z)  (p_down: Z) ,
  “ ((m1 (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ ((m2 (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) = ((@Some Z) (v))) ”
  &&  “ (retval = v) ”
  &&  (store_hash_skeleton h (KP.remove_map (m1) (k)) )
  **  (store_string key k )
  **  ((removed) # Int  |-> 1)
  **  ((@store_map Z Z) store_uint (PV.remove_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "key")) # Ptr  |-> key0)
  **  (store_string key0 k )
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "up")) # Ptr  |-> p_up)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "down")) # Ptr  |-> p_down)
  **  ((&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) # UInt  |-> v))))
  F.
End WithCEnv.
End hashtbl_remove.
Module hashtbl_findref.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * i8],  * u32)%ctype :=
  fun F =>
ALL (m: ((@list Z) -> (@option Z))),
ALL (k: (@list Z)),
HoareFun ([ * struct "hashtbl";  * i8],  * u32)%ctype
  (fun '((_ as h), (_ as key)) =>
  ((store_hash_skeleton h m )
  **  (store_string key k )))
  (fun '((_ as h), (_ as key)) retval =>
(orp
  (“ ((m (k)) = (@None Z)) ”
  &&  “ (retval = 0) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))
  (EX (p: Z) ,
  “ ((m (k)) = ((@Some Z) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")))) ”
  &&  “ (retval = &(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) ”
  &&  (store_hash_skeleton h m )
  **  (store_string key k ))))
  F.
End WithCEnv.
End hashtbl_findref.
Module hashtbl_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * i8;  * i32], u32)%ctype :=
  fun F =>
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (k: (@list Z)),
HoareFun ([ * struct "hashtbl";  * i8;  * i32], u32)%ctype
  (fun '((_ as h), ((_ as key), (_ as valid))) =>
  (“ (map_composable m1 m2 ) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |->_)))
  (fun '((_ as h), ((_ as key), (_ as valid))) retval =>
(orp
  (“ ((m1 (k)) = (@None Z)) ”
  &&  “ (retval = 0) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 0))
  (EX (p: Z)  (v: Z) ,
  “ ((m1 (k)) = ((@Some Z) (p))) ”
  &&  “ ((m2 (p)) = ((@Some Z) (v))) ”
  &&  “ (retval = v) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )
  **  ((valid) # Int  |-> 1))))
  F.
End WithCEnv.
End hashtbl_find.
Module hashtbl_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "hashtbl";  * i8; u32], void)%ctype :=
  fun F =>
ALL (m1: ((@list Z) -> (@option Z))),
ALL (m2: (Z -> (@option Z))),
ALL (k: (@list Z)),
HoareFun ([ * struct "hashtbl";  * i8; u32], void)%ctype
  (fun '((_ as h), ((_ as key), (_ as val))) =>
  (“ ((m1 (k)) = (@None Z)) ”
  &&  (store_hash_skeleton h m1 )
  **  ((@store_map Z Z) store_uint m2 )
  **  (store_string key k )))
  (fun '((_ as h), ((_ as key), (_ as val))) (_ : unit) =>
  (EX (p: Z) ,
  (store_hash_skeleton h (KP.insert_map (m1) (k) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val"))) )
  **  ((@store_map Z Z) store_uint (PV.insert_map (m2) (&(((RE_const (p) (FET_struct "blist"))) ->ₛ "val")) (val)) )))
  F.
End WithCEnv.
End hashtbl_add.
Module create_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "hashtbl")%ctype :=
  fun F =>
HoareFun ([],  * struct "hashtbl")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  ((store_hash_skeleton retval (@empty_map (@list Z) Z) )
  **  ((@store_map Z Z) store_uint (@empty_map Z Z) )))
  F.
End WithCEnv.
End create_hashtbl.
End Specs.

Module FnPtrSpec.
Module hashtbl_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_clear" ) ) Specs.hashtbl_clear.default.
End WithCEnv.
End hashtbl_clear.
Module hashtbl_free_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_free_blist" ) ) Specs.hashtbl_free_blist.default.
End WithCEnv.
End hashtbl_free_blist.
Module init_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "init_hashtbl" ) ) Specs.init_hashtbl.default.
End WithCEnv.
End init_hashtbl.
Module create_bucks.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_bucks" ) ) Specs.create_bucks.default.
End WithCEnv.
End create_bucks.
Module free_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_string" ) ) Specs.free_string.default.
End WithCEnv.
End free_string.
Module string_equal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "string_equal" ) ) Specs.string_equal.default.
End WithCEnv.
End string_equal.
Module hash_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hash_string" ) ) Specs.hash_string.default.
End WithCEnv.
End hash_string.
Module free_hashtbl_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_hashtbl_struct" ) ) Specs.free_hashtbl_struct.default.
End WithCEnv.
End free_hashtbl_struct.
Module free_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_blist" ) ) Specs.free_blist.default.
End WithCEnv.
End free_blist.
Module free_blist_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_blist_array" ) ) Specs.free_blist_array.default.
End WithCEnv.
End free_blist_array.
Module malloc_blist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_blist" ) ) Specs.malloc_blist.default.
End WithCEnv.
End malloc_blist.
Module malloc_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_hashtbl" ) ) Specs.malloc_hashtbl.default.
End WithCEnv.
End malloc_hashtbl.
Module malloc_blist_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_blist_array" ) ) Specs.malloc_blist_array.default.
End WithCEnv.
End malloc_blist_array.
Module free_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_hashtbl" ) ) Specs.free_hashtbl.default.
End WithCEnv.
End free_hashtbl.
Module hashtbl_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_remove" ) ) Specs.hashtbl_remove.default.
End WithCEnv.
End hashtbl_remove.
Module hashtbl_findref.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_findref" ) ) Specs.hashtbl_findref.default.
End WithCEnv.
End hashtbl_findref.
Module hashtbl_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_find" ) ) Specs.hashtbl_find.default.
End WithCEnv.
End hashtbl_find.
Module hashtbl_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hashtbl_add" ) ) Specs.hashtbl_add.default.
End WithCEnv.
End hashtbl_add.
Module create_hashtbl.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_hashtbl" ) ) Specs.create_hashtbl.default.
End WithCEnv.
End create_hashtbl.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouthashtbl : @RecordLayouthashtbl CEnv hashtbl_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutblist : @RecordLayoutblist CEnv hashtbl_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
