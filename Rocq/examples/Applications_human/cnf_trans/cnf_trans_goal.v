From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import smt_lang_lib.
Require Import cnf_trans_lib.
Require Import malloc.
Require Import super_poly_sll2.
Local Open Scope sac.

Module Specs.
Module prop2cnf.
Definition default : naive_C_Rules.Spec ([ * struct "SmtProp";  * struct "PreData"], i32)%ctype :=
  fun F =>
ALL (prop: smt_prop),
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
HoareFun ([ * struct "SmtProp";  * struct "PreData"], i32)%ctype
  (fun '((_ as p), (_ as data)) =>
  (“ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p), (_ as data)) retval =>
  (EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z)  (res: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (retval = res) ”
  &&  “ (res <> 0) ”
  &&  “ (res <= pcnt') ”
  &&  “ ((-res) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )))
  F.
End prop2cnf.
Module clause_gen_binary.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * struct "PreData"], void)%ctype :=
  fun F =>
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
ALL (bop: SmtPropBop),
ALL (max_size: Z),
HoareFun ([i32; i32; i32; i32;  * struct "PreData"], void)%ctype
  (fun '((_ as p1), ((_ as p2), ((_ as p3), ((_ as op), (_ as data))))) =>
  (“ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p1), ((_ as p2), ((_ as p3), ((_ as op), (_ as data))))) (_ : unit) =>
  (“ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )))
  F.
End clause_gen_binary.
Module clause_gen_unary.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "PreData"], void)%ctype :=
  fun F =>
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
ALL (max_size: Z),
HoareFun ([i32; i32;  * struct "PreData"], void)%ctype
  (fun '((_ as p2), ((_ as p3), (_ as data))) =>
  (“ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p2), ((_ as p3), (_ as data))) (_ : unit) =>
  (“ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p2) (p3))) (clist)) pcnt (ccnt + 2 ) )))
  F.
End clause_gen_unary.
Module free_cnf_list.
Definition default : naive_C_Rules.Spec ([ * struct "cnf_list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "cnf_list"], void)%ctype
  (fun list_2 =>
  (EX (s: Z)  (c: Z)  (n: Z) ,
  “ (list_2 <> 0) ”
  &&  ((&((list_2)  # "cnf_list" ->ₛ "size")) # Int  |-> s)
  **  ((&((list_2)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> c)
  **  ((&((list_2)  # "cnf_list" ->ₛ "next")) # Ptr  |-> n)))
  (fun list_2 (_ : unit) =>
  (TT && emp ))
  F.
End free_cnf_list.
Module malloc_cnf_list.
Definition default : naive_C_Rules.Spec ([],  * struct "cnf_list")%ctype :=
  fun F =>
HoareFun ([],  * struct "cnf_list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)))
  F.
End malloc_cnf_list.
Module free_int_array.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32], void)%ctype
  (fun array =>
  (EX (n: Z)  (l: (@list Z)) ,
  “ (array <> 0) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full array n l )))
  (fun array (_ : unit) =>
  (TT && emp ))
  F.
End free_int_array.
Module malloc_int_array.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun size =>
  (“ (size > 0) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval size (all_zero_list (size)) )))
  F.
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module prop2cnf.
Definition default : Assertion :=
  func_ptr_spec ( &( "prop2cnf" ) ) Specs.prop2cnf.default.
End prop2cnf.
Module clause_gen_binary.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_gen_binary" ) ) Specs.clause_gen_binary.default.
End clause_gen_binary.
Module clause_gen_unary.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_gen_unary" ) ) Specs.clause_gen_unary.default.
End clause_gen_unary.
Module free_cnf_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_cnf_list" ) ) Specs.free_cnf_list.default.
End free_cnf_list.
Module malloc_cnf_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_cnf_list" ) ) Specs.malloc_cnf_list.default.
End malloc_cnf_list.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
End FnPtrSpec.

(*----- Function clause_gen_unary -----*)

Definition clause_gen_unary_safety_wit_1 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z)  (PreH1 : (p2 <> 0)) (PreH2 : (p3 <> 0)) (PreH3 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH4 : (p2 <= pcnt)) (PreH5 : (p3 <= pcnt)) (PreH6 : ((-p2) <= pcnt)) (PreH7 : ((-p3) <= pcnt)) (PreH8 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH9 : (max_size <= 40000)) (PreH10 : (pcnt <= 40000)),
  ((( &( "size" ) )) # Int  |->_)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_unary_safety_wit_2 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_unary_safety_wit_3 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_unary_safety_wit_4 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_unary_safety_wit_5 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_unary_safety_wit_6 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_unary_safety_wit_7 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_unary_safety_wit_8 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH15 : (max_size <= 40000)) (PreH16 : (pcnt <= 40000)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_3)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_4)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 2 )) ”
.

Definition clause_gen_unary_safety_wit_9 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH15 : (max_size <= 40000)) (PreH16 : (pcnt <= 40000)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_3)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_4)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_unary_return_wit_1 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH15 : (max_size <= 40000)) (PreH16 : (pcnt <= 40000)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_3)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 2 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p2) (p3))) (clist)) pcnt (ccnt + 2 ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 2 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 2 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : (data <> 0)) (PreH8 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p2) <= pcnt)) (PreH19 : ((-p3) <= pcnt)) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_3)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 2 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p2) (p3))) (clist)) pcnt (ccnt + 2 ) )
).

Definition clause_gen_unary_return_wit_1_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 2 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 2 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : (data <> 0)) (PreH8 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p2) <= pcnt)) (PreH19 : ((-p3) <= pcnt)) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_3)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 2 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p2) (p3))) (clist)) pcnt (ccnt + 2 ) )
.

Definition clause_gen_unary_partial_solve_wit_1 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z)  (PreH1 : (p2 <> 0)) (PreH2 : (p3 <> 0)) (PreH3 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH4 : (p2 <= pcnt)) (PreH5 : (p3 <= pcnt)) (PreH6 : ((-p2) <= pcnt)) (PreH7 : ((-p3) <= pcnt)) (PreH8 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH9 : (max_size <= 40000)) (PreH10 : (pcnt <= 40000)),
  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_2 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (p2 <> 0)) (PreH3 : (p3 <> 0)) (PreH4 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH5 : (p2 <= pcnt)) (PreH6 : (p3 <= pcnt)) (PreH7 : ((-p2) <= pcnt)) (PreH8 : ((-p3) <= pcnt)) (PreH9 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH10 : (max_size <= 40000)) (PreH11 : (pcnt <= 40000)),
  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_3 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_4 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (((retval + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 1 0 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_5 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_6 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 1 0 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_7 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH11 : (max_size <= 40000)) (PreH12 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_8 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (p2 <> 0)) (PreH5 : (p3 <> 0)) (PreH6 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH7 : (p2 <= pcnt)) (PreH8 : (p3 <= pcnt)) (PreH9 : ((-p2) <= pcnt)) (PreH10 : ((-p3) <= pcnt)) (PreH11 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH12 : (max_size <= 40000)) (PreH13 : (pcnt <= 40000)),
  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_unary_partial_solve_wit_9 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (max_size: Z) (p2: Z) (p3: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p2 <> 0)) (PreH6 : (p3 <> 0)) (PreH7 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH8 : (p2 <= pcnt)) (PreH9 : (p3 <= pcnt)) (PreH10 : ((-p2) <= pcnt)) (PreH11 : ((-p3) <= pcnt)) (PreH12 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH13 : (max_size <= 40000)) (PreH14 : (pcnt <= 40000)),
  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_4)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_4)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_3)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_4)
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
.

Definition clause_gen_unary_which_implies_wit_1 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (data: Z) ,
  (store_predata data clist pcnt ccnt )
|--
  EX (y: Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (data: Z) ,
  (store_predata data clist pcnt ccnt )
|--
  EX (y: Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
).

(*----- Function clause_gen_binary -----*)

Definition clause_gen_binary_safety_wit_1 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z)  (PreH1 : (p1 <> 0)) (PreH2 : (p2 <> 0)) (PreH3 : (p3 <> 0)) (PreH4 : (p1 <= pcnt)) (PreH5 : (p2 <= pcnt)) (PreH6 : (p3 <= pcnt)) (PreH7 : ((-p1) <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH11 : (op = (SmtPBID (bop)))) (PreH12 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH13 : (max_size <= 40000)) (PreH14 : (pcnt <= 40000)),
  ((( &( "size" ) )) # Int  |->_)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_2 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)),
  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_3 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_4 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_5 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_6 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_7 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_8 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_9 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_10 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_11 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_12 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_13 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_14 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_15 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_16 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_17 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 3 )) ”
.

Definition clause_gen_binary_safety_wit_18 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_19 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 3 )) ”
.

Definition clause_gen_binary_safety_wit_20 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_21 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_22 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_23 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_24 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_25 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_26 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_27 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_28 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_29 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_30 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_31 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_32 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_33 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_34 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_35 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_36 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 3 )) ”
.

Definition clause_gen_binary_safety_wit_37 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_38 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 3 )) ”
.

Definition clause_gen_binary_safety_wit_39 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_40 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_41 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_42 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_43 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_44 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_45 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_46 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_47 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_48 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_49 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_50 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_51 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 3 )) ”
.

Definition clause_gen_binary_safety_wit_52 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_53 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_54 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition clause_gen_binary_safety_wit_55 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_56 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 <> op)) (PreH21 : (2 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_57 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_58 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_59 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_60 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_61 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_62 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_63 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_64 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_65 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_66 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_67 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p2 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_68 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_69 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_70 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_71 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_72 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_73 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_74 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p3 <> (INT_MIN)) ”
.

Definition clause_gen_binary_safety_wit_75 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 4 )) ”
.

Definition clause_gen_binary_safety_wit_76 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition clause_gen_binary_safety_wit_77 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clause_gen_binary_safety_wit_78 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition clause_gen_binary_safety_wit_79 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_80 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 <> op)) (PreH21 : (2 <> op)) (PreH22 : (3 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 <> op)) (PreH21 : (2 <> op)) (PreH22 : (3 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
).

Definition clause_gen_binary_safety_wit_80_split_goal_1 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 <> op)) (PreH21 : (2 <> op)) (PreH22 : (3 <> op)),
  ((( &( "cnt" ) )) # Int  |-> 0)
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_81 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 <> p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_82 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 = p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_83 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 <> p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_84 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 = p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_85 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 <> p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 <> op)) (PreH28 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_86 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 = p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 <> op)) (PreH28 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_87 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 <> p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 <> op)) (PreH28 : (2 <> op)) (PreH29 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_88 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH3 : (retval_8 <> 0)) (PreH4 : (retval_7 <> 0)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (p1 = p2)) (PreH8 : (retval_4 <> 0)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (p1 <> 0)) (PreH13 : (p2 <> 0)) (PreH14 : (p3 <> 0)) (PreH15 : (p1 <= pcnt)) (PreH16 : (p2 <= pcnt)) (PreH17 : (p3 <= pcnt)) (PreH18 : ((-p1) <= pcnt)) (PreH19 : ((-p2) <= pcnt)) (PreH20 : ((-p3) <= pcnt)) (PreH21 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH22 : (op = (SmtPBID (bop)))) (PreH23 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH24 : (max_size <= 40000)) (PreH25 : (pcnt <= 40000)) (PreH26 : (1 <> op)) (PreH27 : (0 <> op)) (PreH28 : (2 <> op)) (PreH29 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_89 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_90 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_91 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_92 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_93 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_94 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_95 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_96 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_97 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 1 )) ”
.

Definition clause_gen_binary_safety_wit_98 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_99 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 1 )) ”
.

Definition clause_gen_binary_safety_wit_100 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 1 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clause_gen_binary_safety_wit_101 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_102 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_103 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_104 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_105 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_106 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) <> 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 <> p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition clause_gen_binary_safety_wit_107 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_108 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 = p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_109 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_110 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 = p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_111 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 <> op)) (PreH30 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_112 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) = 2)) (PreH2 : ((0 + 4 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 <> op)) (PreH30 : (2 <> op)) (PreH31 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_113 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_114 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 = p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_115 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_116 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 = p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_117 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 2)) (PreH2 : ((0 + 3 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 <> op)) (PreH30 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_118 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) <> 2)) (PreH2 : ((0 + 4 ) <> 1)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH5 : (retval_8 <> 0)) (PreH6 : (retval_7 <> 0)) (PreH7 : (retval_6 <> 0)) (PreH8 : (retval_5 <> 0)) (PreH9 : (p1 <> p2)) (PreH10 : (retval_4 <> 0)) (PreH11 : (retval_3 <> 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (p1 <> 0)) (PreH15 : (p2 <> 0)) (PreH16 : (p3 <> 0)) (PreH17 : (p1 <= pcnt)) (PreH18 : (p2 <= pcnt)) (PreH19 : (p3 <= pcnt)) (PreH20 : ((-p1) <= pcnt)) (PreH21 : ((-p2) <= pcnt)) (PreH22 : ((-p3) <= pcnt)) (PreH23 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH24 : (op = (SmtPBID (bop)))) (PreH25 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH26 : (max_size <= 40000)) (PreH27 : (pcnt <= 40000)) (PreH28 : (1 <> op)) (PreH29 : (0 <> op)) (PreH30 : (2 <> op)) (PreH31 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_119 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_120 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_121 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_122 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_123 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) <> 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_124 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) = 3)) (PreH2 : ((0 + 4 ) <> 2)) (PreH3 : ((0 + 4 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 <> op)) (PreH32 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ False ”
.

Definition clause_gen_binary_safety_wit_125 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 3 )) ”
.

Definition clause_gen_binary_safety_wit_126 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_127 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 3 )) ”
.

Definition clause_gen_binary_safety_wit_128 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_129 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 3 )) ”
.

Definition clause_gen_binary_safety_wit_130 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_131 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 3 )) ”
.

Definition clause_gen_binary_safety_wit_132 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_133 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 3 )) ”
.

Definition clause_gen_binary_safety_wit_134 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 3 ))
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition clause_gen_binary_safety_wit_135 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) <> 3)) (PreH2 : ((0 + 4 ) <> 2)) (PreH3 : ((0 + 4 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 <> op)) (PreH32 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_8)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((ccnt + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ccnt + 4 )) ”
.

Definition clause_gen_binary_safety_wit_136 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) <> 3)) (PreH2 : ((0 + 4 ) <> 2)) (PreH3 : ((0 + 4 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 <> op)) (PreH32 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "list4" ) )) # Ptr  |-> retval_8)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_8)
  **  ((( &( "list3" ) )) # Ptr  |-> retval_7)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((( &( "list2" ) )) # Ptr  |-> retval_6)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  ((( &( "list1" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  ((( &( "cnt" ) )) # Int  |-> (0 + 4 ))
  **  ((( &( "clause4" ) )) # Ptr  |-> retval_4)
  **  ((( &( "clause3" ) )) # Ptr  |-> retval_3)
  **  ((( &( "clause2" ) )) # Ptr  |-> retval_2)
  **  ((( &( "clause1" ) )) # Ptr  |-> retval)
  **  ((( &( "size" ) )) # Int  |-> 3)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p3" ) )) # Int  |-> p3)
  **  ((( &( "op" ) )) # Int  |-> op)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition clause_gen_binary_return_wit_1 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 1 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 1 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 1 ) = 1)) (PreH8 : (data <> 0)) (PreH9 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH10 : (retval_8 <> 0)) (PreH11 : (retval_7 <> 0)) (PreH12 : (retval_6 <> 0)) (PreH13 : (retval_5 <> 0)) (PreH14 : (p1 = p2)) (PreH15 : (retval_4 <> 0)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : (p1 <> 0)) (PreH20 : (p2 <> 0)) (PreH21 : (p3 <> 0)) (PreH22 : (p1 <= pcnt)) (PreH23 : (p2 <= pcnt)) (PreH24 : (p3 <= pcnt)) (PreH25 : ((-p1) <= pcnt)) (PreH26 : ((-p2) <= pcnt)) (PreH27 : ((-p3) <= pcnt)) (PreH28 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH29 : (op = (SmtPBID (bop)))) (PreH30 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH31 : (max_size <= 40000)) (PreH32 : (pcnt <= 40000)) (PreH33 : (1 <> op)) (PreH34 : (0 <> op)) (PreH35 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_1_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 1 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 1 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 1 ) = 1)) (PreH8 : (data <> 0)) (PreH9 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH10 : (retval_8 <> 0)) (PreH11 : (retval_7 <> 0)) (PreH12 : (retval_6 <> 0)) (PreH13 : (retval_5 <> 0)) (PreH14 : (p1 = p2)) (PreH15 : (retval_4 <> 0)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : (p1 <> 0)) (PreH20 : (p2 <> 0)) (PreH21 : (p3 <> 0)) (PreH22 : (p1 <= pcnt)) (PreH23 : (p2 <= pcnt)) (PreH24 : (p3 <= pcnt)) (PreH25 : ((-p1) <= pcnt)) (PreH26 : ((-p2) <= pcnt)) (PreH27 : ((-p3) <= pcnt)) (PreH28 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH29 : (op = (SmtPBID (bop)))) (PreH30 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH31 : (max_size <= 40000)) (PreH32 : (pcnt <= 40000)) (PreH33 : (1 <> op)) (PreH34 : (0 <> op)) (PreH35 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_2 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 1 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 1 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 1 ) = 1)) (PreH8 : (data <> 0)) (PreH9 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH10 : (retval_8 <> 0)) (PreH11 : (retval_7 <> 0)) (PreH12 : (retval_6 <> 0)) (PreH13 : (retval_5 <> 0)) (PreH14 : (p1 = p2)) (PreH15 : (retval_4 <> 0)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : (p1 <> 0)) (PreH20 : (p2 <> 0)) (PreH21 : (p3 <> 0)) (PreH22 : (p1 <= pcnt)) (PreH23 : (p2 <= pcnt)) (PreH24 : (p3 <= pcnt)) (PreH25 : ((-p1) <= pcnt)) (PreH26 : ((-p2) <= pcnt)) (PreH27 : ((-p3) <= pcnt)) (PreH28 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH29 : (op = (SmtPBID (bop)))) (PreH30 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH31 : (max_size <= 40000)) (PreH32 : (pcnt <= 40000)) (PreH33 : (1 <> op)) (PreH34 : (0 <> op)) (PreH35 : (2 <> op)) (PreH36 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_2_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 1 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 1 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 1 ) = 1)) (PreH8 : (data <> 0)) (PreH9 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH10 : (retval_8 <> 0)) (PreH11 : (retval_7 <> 0)) (PreH12 : (retval_6 <> 0)) (PreH13 : (retval_5 <> 0)) (PreH14 : (p1 = p2)) (PreH15 : (retval_4 <> 0)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : (p1 <> 0)) (PreH20 : (p2 <> 0)) (PreH21 : (p3 <> 0)) (PreH22 : (p1 <= pcnt)) (PreH23 : (p2 <= pcnt)) (PreH24 : (p3 <= pcnt)) (PreH25 : ((-p1) <= pcnt)) (PreH26 : ((-p2) <= pcnt)) (PreH27 : ((-p3) <= pcnt)) (PreH28 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH29 : (op = (SmtPBID (bop)))) (PreH30 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH31 : (max_size <= 40000)) (PreH32 : (pcnt <= 40000)) (PreH33 : (1 <> op)) (PreH34 : (0 <> op)) (PreH35 : (2 <> op)) (PreH36 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_3 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_3_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_4 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 = p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_4_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 = p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_5 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_5_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_6 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 = p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_6_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 = p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_7 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 <> op)) (PreH37 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_7_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 3 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 3 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 3 ) = 3)) (PreH8 : ((0 + 3 ) <> 2)) (PreH9 : ((0 + 3 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 <> op)) (PreH37 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_return_wit_8 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 4 ) <> 3)) (PreH2 : ((0 + 4 ) <> 2)) (PreH3 : ((0 + 4 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 <> op)) (PreH32 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 4 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_8)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
|--
  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 4 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 4 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 4 ) <> 3)) (PreH8 : ((0 + 4 ) <> 2)) (PreH9 : ((0 + 4 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 <> op)) (PreH37 : (2 <> op)) (PreH38 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 4 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_8)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
).

Definition clause_gen_binary_return_wit_8_split_goal_spatial :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : ((ccnt + 4 ) <= INT_MAX)) (PreH3 : (pcnt <= INT_MAX)) (PreH4 : (3 >= INT_MIN)) (PreH5 : ((ccnt + 4 ) >= INT_MIN)) (PreH6 : (pcnt >= INT_MIN)) (PreH7 : ((0 + 4 ) <> 3)) (PreH8 : ((0 + 4 ) <> 2)) (PreH9 : ((0 + 4 ) <> 1)) (PreH10 : (data <> 0)) (PreH11 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH12 : (retval_8 <> 0)) (PreH13 : (retval_7 <> 0)) (PreH14 : (retval_6 <> 0)) (PreH15 : (retval_5 <> 0)) (PreH16 : (p1 <> p2)) (PreH17 : (retval_4 <> 0)) (PreH18 : (retval_3 <> 0)) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : (p1 <> 0)) (PreH22 : (p2 <> 0)) (PreH23 : (p3 <> 0)) (PreH24 : (p1 <= pcnt)) (PreH25 : (p2 <= pcnt)) (PreH26 : (p3 <= pcnt)) (PreH27 : ((-p1) <= pcnt)) (PreH28 : ((-p2) <= pcnt)) (PreH29 : ((-p3) <= pcnt)) (PreH30 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH31 : (op = (SmtPBID (bop)))) (PreH32 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH33 : (max_size <= 40000)) (PreH34 : (pcnt <= 40000)) (PreH35 : (1 <> op)) (PreH36 : (0 <> op)) (PreH37 : (2 <> op)) (PreH38 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 4 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_8)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
|--
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )
.

Definition clause_gen_binary_partial_solve_wit_1 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z)  (PreH1 : (p1 <> 0)) (PreH2 : (p2 <> 0)) (PreH3 : (p3 <> 0)) (PreH4 : (p1 <= pcnt)) (PreH5 : (p2 <= pcnt)) (PreH6 : (p3 <= pcnt)) (PreH7 : ((-p1) <= pcnt)) (PreH8 : ((-p2) <= pcnt)) (PreH9 : ((-p3) <= pcnt)) (PreH10 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH11 : (op = (SmtPBID (bop)))) (PreH12 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH13 : (max_size <= 40000)) (PreH14 : (pcnt <= 40000)),
  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_2 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (p1 <> 0)) (PreH3 : (p2 <> 0)) (PreH4 : (p3 <> 0)) (PreH5 : (p1 <= pcnt)) (PreH6 : (p2 <= pcnt)) (PreH7 : (p3 <= pcnt)) (PreH8 : ((-p1) <= pcnt)) (PreH9 : ((-p2) <= pcnt)) (PreH10 : ((-p3) <= pcnt)) (PreH11 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH12 : (op = (SmtPBID (bop)))) (PreH13 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH14 : (max_size <= 40000)) (PreH15 : (pcnt <= 40000)),
  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_3 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (p1 <> 0)) (PreH4 : (p2 <> 0)) (PreH5 : (p3 <> 0)) (PreH6 : (p1 <= pcnt)) (PreH7 : (p2 <= pcnt)) (PreH8 : (p3 <= pcnt)) (PreH9 : ((-p1) <= pcnt)) (PreH10 : ((-p2) <= pcnt)) (PreH11 : ((-p3) <= pcnt)) (PreH12 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH13 : (op = (SmtPBID (bop)))) (PreH14 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH15 : (max_size <= 40000)) (PreH16 : (pcnt <= 40000)),
  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_4 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (p1 <> 0)) (PreH5 : (p2 <> 0)) (PreH6 : (p3 <> 0)) (PreH7 : (p1 <= pcnt)) (PreH8 : (p2 <= pcnt)) (PreH9 : (p3 <= pcnt)) (PreH10 : ((-p1) <= pcnt)) (PreH11 : ((-p2) <= pcnt)) (PreH12 : ((-p3) <= pcnt)) (PreH13 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH14 : (op = (SmtPBID (bop)))) (PreH15 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH16 : (max_size <= 40000)) (PreH17 : (pcnt <= 40000)),
  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (3 > 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_5 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_6 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_7 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_8 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 1 0 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_9 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_10 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_11 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_3 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 2 0 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_12 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_13 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_14 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_15 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_16 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_17 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (p1 <> 0)) (PreH6 : (p2 <> 0)) (PreH7 : (p3 <> 0)) (PreH8 : (p1 <= pcnt)) (PreH9 : (p2 <= pcnt)) (PreH10 : (p3 <= pcnt)) (PreH11 : ((-p1) <= pcnt)) (PreH12 : ((-p2) <= pcnt)) (PreH13 : ((-p3) <= pcnt)) (PreH14 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH15 : (op = (SmtPBID (bop)))) (PreH16 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH17 : (max_size <= 40000)) (PreH18 : (pcnt <= 40000)) (PreH19 : (1 <> op)) (PreH20 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 1 0 3 ((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_18 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_19 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_20 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_3 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 2 0 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_21 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_22 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_23 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_24 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_25 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_26 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 1 0 3 ((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_27 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_28 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_29 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval_3 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 2 0 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_30 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_31 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_32 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_33 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 2 0 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_34 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_35 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_36 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_2 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_2 2 0 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_37 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_3 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_38 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_3 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 1 0 3 ((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_39 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_3 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_3 2 0 3 ((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_40 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_4 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_4 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_41 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_4 + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_4 1 0 3 ((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_42 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval_4 + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval_4 2 0 3 ((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_43 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (IntArray.full retval 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 3 (all_zero_list (3)) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_44 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_45 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_46 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_47 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_48 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_49 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_50 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 <> p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_51 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (p1 = p2)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p3 <> 0)) (PreH9 : (p1 <= pcnt)) (PreH10 : (p2 <= pcnt)) (PreH11 : (p3 <= pcnt)) (PreH12 : ((-p1) <= pcnt)) (PreH13 : ((-p2) <= pcnt)) (PreH14 : ((-p3) <= pcnt)) (PreH15 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH16 : (op = (SmtPBID (bop)))) (PreH17 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH18 : (max_size <= 40000)) (PreH19 : (pcnt <= 40000)) (PreH20 : (1 <> op)) (PreH21 : (0 <> op)) (PreH22 : (2 <> op)) (PreH23 : (3 = op)),
  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_52 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 <> p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_53 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 = p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_54 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 <> p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_55 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 = p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_56 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 <> p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 <> op)) (PreH23 : (2 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_57 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 = p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 <> op)) (PreH23 : (2 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_58 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 <> p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 <> op)) (PreH23 : (2 <> op)) (PreH24 : (3 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_59 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (p1 = p2)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p3 <> 0)) (PreH10 : (p1 <= pcnt)) (PreH11 : (p2 <= pcnt)) (PreH12 : (p3 <= pcnt)) (PreH13 : ((-p1) <= pcnt)) (PreH14 : ((-p2) <= pcnt)) (PreH15 : ((-p3) <= pcnt)) (PreH16 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH17 : (op = (SmtPBID (bop)))) (PreH18 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH19 : (max_size <= 40000)) (PreH20 : (pcnt <= 40000)) (PreH21 : (1 <> op)) (PreH22 : (0 <> op)) (PreH23 : (2 <> op)) (PreH24 : (3 = op)),
  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_60 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 <> p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_61 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 = p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_62 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 <> p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_63 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 = p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_64 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 <> p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 <> op)) (PreH24 : (2 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_65 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 = p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 <> op)) (PreH24 : (2 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_66 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 <> p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 <> op)) (PreH24 : (2 <> op)) (PreH25 : (3 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_67 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (p1 = p2)) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p3 <> 0)) (PreH11 : (p1 <= pcnt)) (PreH12 : (p2 <= pcnt)) (PreH13 : (p3 <= pcnt)) (PreH14 : ((-p1) <= pcnt)) (PreH15 : ((-p2) <= pcnt)) (PreH16 : ((-p3) <= pcnt)) (PreH17 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH18 : (op = (SmtPBID (bop)))) (PreH19 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH20 : (max_size <= 40000)) (PreH21 : (pcnt <= 40000)) (PreH22 : (1 <> op)) (PreH23 : (0 <> op)) (PreH24 : (2 <> op)) (PreH25 : (3 = op)),
  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_68 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 <> p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_69 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 = p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_70 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 <> p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_71 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 = p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_72 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 <> p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 <> op)) (PreH25 : (2 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_73 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 = p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 <> op)) (PreH25 : (2 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_74 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 <> p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 <> op)) (PreH25 : (2 <> op)) (PreH26 : (3 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_75 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z)  (PreH1 : (retval_7 <> 0)) (PreH2 : (retval_6 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (p1 = p2)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (p1 <> 0)) (PreH10 : (p2 <> 0)) (PreH11 : (p3 <> 0)) (PreH12 : (p1 <= pcnt)) (PreH13 : (p2 <= pcnt)) (PreH14 : (p3 <= pcnt)) (PreH15 : ((-p1) <= pcnt)) (PreH16 : ((-p2) <= pcnt)) (PreH17 : ((-p3) <= pcnt)) (PreH18 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH19 : (op = (SmtPBID (bop)))) (PreH20 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH21 : (max_size <= 40000)) (PreH22 : (pcnt <= 40000)) (PreH23 : (1 <> op)) (PreH24 : (0 <> op)) (PreH25 : (2 <> op)) (PreH26 : (3 = op)),
  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
.

Definition clause_gen_binary_partial_solve_wit_76 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 = p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 <> op)) (PreH26 : (2 <> op)) (PreH27 : (3 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_77 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 <> p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 <> op)) (PreH26 : (2 <> op)) (PreH27 : (3 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_4 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
.

Definition clause_gen_binary_partial_solve_wit_78 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 = p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 <> op)) (PreH26 : (2 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_79 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 <> p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 <> op)) (PreH26 : (2 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_80 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 = p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_81 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 <> p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 <> op)) (PreH25 : (0 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_82 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 = p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_83 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z)  (PreH1 : (retval_8 <> 0)) (PreH2 : (retval_7 <> 0)) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (p1 <> p2)) (PreH6 : (retval_4 <> 0)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p3 <> 0)) (PreH13 : (p1 <= pcnt)) (PreH14 : (p2 <= pcnt)) (PreH15 : (p3 <= pcnt)) (PreH16 : ((-p1) <= pcnt)) (PreH17 : ((-p2) <= pcnt)) (PreH18 : ((-p3) <= pcnt)) (PreH19 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH20 : (op = (SmtPBID (bop)))) (PreH21 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH22 : (max_size <= 40000)) (PreH23 : (pcnt <= 40000)) (PreH24 : (1 = op)),
  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (store_predata data clist pcnt ccnt )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_84 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
|--
  “ (retval_2 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_85 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  (IntArray.full retval_2 3 (all_zero_list (3)) )
|--
  “ (retval_2 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (IntArray.full retval_2 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_86 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
|--
  “ (retval_3 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_87 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  (IntArray.full retval_3 3 (all_zero_list (3)) )
|--
  “ (retval_3 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (IntArray.full retval_3 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
.

Definition clause_gen_binary_partial_solve_wit_88 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_89 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_90 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_6 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_91 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_6 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_92 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_7 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_93 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_7 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_94 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_95 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 1 ) = 1)) (PreH2 : (data <> 0)) (PreH3 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH4 : (retval_8 <> 0)) (PreH5 : (retval_7 <> 0)) (PreH6 : (retval_6 <> 0)) (PreH7 : (retval_5 <> 0)) (PreH8 : (p1 = p2)) (PreH9 : (retval_4 <> 0)) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval <> 0)) (PreH13 : (p1 <> 0)) (PreH14 : (p2 <> 0)) (PreH15 : (p3 <> 0)) (PreH16 : (p1 <= pcnt)) (PreH17 : (p2 <= pcnt)) (PreH18 : (p3 <= pcnt)) (PreH19 : ((-p1) <= pcnt)) (PreH20 : ((-p2) <= pcnt)) (PreH21 : ((-p3) <= pcnt)) (PreH22 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH23 : (op = (SmtPBID (bop)))) (PreH24 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH25 : (max_size <= 40000)) (PreH26 : (pcnt <= 40000)) (PreH27 : (1 <> op)) (PreH28 : (0 <> op)) (PreH29 : (2 <> op)) (PreH30 : (3 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 <> op) ”
  &&  “ (3 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 1 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  (IntArray.full retval 3 ((@replace_Znth Z) (0) (p3) ((all_zero_list (3)))) )
.

Definition clause_gen_binary_partial_solve_wit_96 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_97 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_98 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_99 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_100 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_4 3 (all_zero_list (3)) )
|--
  “ (retval_4 <> 0) ”
  &&  “ (3 > 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  (IntArray.full retval_4 3 (all_zero_list (3)) )
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_101 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_102 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_103 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) (p3) (((@replace_Znth Z) (1) ((-p2)) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_104 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 = p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 = p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p2) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) ((-p3)) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_partial_solve_wit_105 :=
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (max_size: Z) (p1: Z) (p2: Z) (p3: Z) (op: Z) (data: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (y: Z)  (PreH1 : ((0 + 3 ) = 3)) (PreH2 : ((0 + 3 ) <> 2)) (PreH3 : ((0 + 3 ) <> 1)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist)) = ccnt)) (PreH6 : (retval_8 <> 0)) (PreH7 : (retval_7 <> 0)) (PreH8 : (retval_6 <> 0)) (PreH9 : (retval_5 <> 0)) (PreH10 : (p1 <> p2)) (PreH11 : (retval_4 <> 0)) (PreH12 : (retval_3 <> 0)) (PreH13 : (retval_2 <> 0)) (PreH14 : (retval <> 0)) (PreH15 : (p1 <> 0)) (PreH16 : (p2 <> 0)) (PreH17 : (p3 <> 0)) (PreH18 : (p1 <= pcnt)) (PreH19 : (p2 <= pcnt)) (PreH20 : (p3 <= pcnt)) (PreH21 : ((-p1) <= pcnt)) (PreH22 : ((-p2) <= pcnt)) (PreH23 : ((-p3) <= pcnt)) (PreH24 : (((prop_cnt_inf (clist)) + 1 ) <= pcnt)) (PreH25 : (op = (SmtPBID (bop)))) (PreH26 : (((@Zlength (@list Z)) (clist)) <= max_size)) (PreH27 : (max_size <= 40000)) (PreH28 : (pcnt <= 40000)) (PreH29 : (1 <> op)) (PreH30 : (0 <> op)) (PreH31 : (2 = op)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
|--
  “ (retval_8 <> 0) ”
  &&  “ ((0 + 3 ) = 3) ”
  &&  “ ((0 + 3 ) <> 2) ”
  &&  “ ((0 + 3 ) <> 1) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  “ (retval_8 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (p1 <> p2) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  “ (1 <> op) ”
  &&  “ (0 <> op) ”
  &&  “ (2 = op) ”
  &&  ((&((retval_8)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_4)
  **  ((&((retval_8)  # "cnf_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> retval_5)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> (ccnt + 3 ))
  **  (sll_cnf_list y clist )
  **  ((&((retval_7)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_3)
  **  ((&((retval_7)  # "cnf_list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval_2)
  **  ((&((retval_6)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_7)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "size")) # Int  |-> 3)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "clause")) # Ptr  |-> retval)
  **  ((&((retval_5)  # "cnf_list" ->ₛ "next")) # Ptr  |-> retval_6)
  **  (IntArray.full retval_3 3 ((@replace_Znth Z) (2) ((-p3)) (((@replace_Znth Z) (1) (p2) (((@replace_Znth Z) (0) ((-p1)) ((all_zero_list (3)))))))) )
  **  (IntArray.full retval_2 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) ((-p2)) ((all_zero_list (3)))))) )
  **  (IntArray.full retval 3 ((@replace_Znth Z) (1) (p3) (((@replace_Znth Z) (0) (p1) ((all_zero_list (3)))))) )
.

Definition clause_gen_binary_which_implies_wit_1 :=
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (data: Z) ,
  (store_predata data clist pcnt ccnt )
|--
  EX (y: Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
) \/
(
forall (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (bop: SmtPropBop) (data: Z) ,
  (store_predata data clist pcnt ccnt )
|--
  EX (y: Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist)) = ccnt) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y)
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt)
  **  (sll_cnf_list y clist )
).

(*----- Function prop2cnf -----*)

Definition prop2cnf_safety_wit_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : ((SmtProp_size (prop)) <= 10000)) (PreH3 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH4 : (pcnt <= (40000 - (SmtProp_size (prop)) ))),
  ((( &( "res" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_SmtProp p prop )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prop2cnf_safety_wit_2 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition prop2cnf_safety_wit_3 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt'_2 <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH5 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH6 : (pcnt'_2 >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH8 : (p2 <> 0)) (PreH9 : (p2 <= pcnt'_2)) (PreH10 : ((-p2) <= pcnt'_2)) (PreH11 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH12 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH13 : (pcnt <= pcnt'_1)) (PreH14 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH15 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH16 : (p1 <> 0)) (PreH17 : (p1 <= pcnt'_1)) (PreH18 : ((-p1) <= pcnt'_1)) (PreH19 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH20 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH21 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH22 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH23 : (prop = (SmtB (op') (lt') (rt')))) (PreH24 : (p <> 0)) (PreH25 : (t' = (SmtPTID (prop)))) (PreH26 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH27 : ((SmtProp_size (prop)) <= 10000)) (PreH28 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH29 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH30 : (t' = 5)) (PreH31 : (v_3 = (SmtPBID (op')))) (PreH32 : (p_type = (SmtPTID (prop)))) (PreH33 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((pcnt'_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pcnt'_2 + 1 )) ”
.

Definition prop2cnf_safety_wit_4 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt'_2 <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH5 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH6 : (pcnt'_2 >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH8 : (p2 <> 0)) (PreH9 : (p2 <= pcnt'_2)) (PreH10 : ((-p2) <= pcnt'_2)) (PreH11 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH12 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH13 : (pcnt <= pcnt'_1)) (PreH14 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH15 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH16 : (p1 <> 0)) (PreH17 : (p1 <= pcnt'_1)) (PreH18 : ((-p1) <= pcnt'_1)) (PreH19 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH20 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH21 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH22 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH23 : (prop = (SmtB (op') (lt') (rt')))) (PreH24 : (p <> 0)) (PreH25 : (t' = (SmtPTID (prop)))) (PreH26 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH27 : ((SmtProp_size (prop)) <= 10000)) (PreH28 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH29 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH30 : (t' = 5)) (PreH31 : (v_3 = (SmtPBID (op')))) (PreH32 : (p_type = (SmtPTID (prop)))) (PreH33 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prop2cnf_safety_wit_5 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition prop2cnf_safety_wit_6 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt' <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH5 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH6 : (pcnt' >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH8 : (p1 <> 0)) (PreH9 : (p1 <= pcnt')) (PreH10 : ((-p1) <= pcnt')) (PreH11 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH12 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH13 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH14 : (prop = (SmtU (op') (sub_prop')))) (PreH15 : (p <> 0)) (PreH16 : (t' = (SmtPTID (prop)))) (PreH17 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH18 : ((SmtProp_size (prop)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH20 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH21 : (t' <> 5)) (PreH22 : (t' = 6)) (PreH23 : (v_2 = (SmtPUID (op')))) (PreH24 : (p_type = (SmtPTID (prop)))) (PreH25 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((pcnt' + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pcnt' + 1 )) ”
.

Definition prop2cnf_safety_wit_7 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt' <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH5 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH6 : (pcnt' >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH8 : (p1 <> 0)) (PreH9 : (p1 <= pcnt')) (PreH10 : ((-p1) <= pcnt')) (PreH11 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH12 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH13 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH14 : (prop = (SmtU (op') (sub_prop')))) (PreH15 : (p <> 0)) (PreH16 : (t' = (SmtPTID (prop)))) (PreH17 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH18 : ((SmtProp_size (prop)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH20 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH21 : (t' <> 5)) (PreH22 : (t' = 6)) (PreH23 : (v_2 = (SmtPUID (op')))) (PreH24 : (p_type = (SmtPTID (prop)))) (PreH25 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prop2cnf_safety_wit_8 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 <> t)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition prop2cnf_safety_wit_9 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 <> t)) (PreH8 : (7 <> t)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 <> t)) (PreH8 : (7 <> t)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
).

Definition prop2cnf_safety_wit_9_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 <> t)) (PreH8 : (7 <> t)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (store_predata data clist pcnt ccnt )
|--
  “ False ”
.

Definition prop2cnf_entail_wit_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z) (retval: Z) (clist': (@list (@list Z))) (pcnt': Z) (ccnt': Z) (res: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : (retval = res)) (PreH3 : (res <> 0)) (PreH4 : (res <= pcnt')) (PreH5 : ((-res) <= pcnt')) (PreH6 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH7 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH8 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH9 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH10 : ((SmtProp_size (lt)) <= 10000)) (PreH11 : ((SmtProp_size (rt)) <= 10000)) (PreH12 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH13 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH14 : (prop = (SmtB (op) (lt) (rt)))) (PreH15 : (p <> 0)) (PreH16 : (t = (SmtPTID (prop)))) (PreH17 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH18 : ((SmtProp_size (prop)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH20 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH21 : (5 = t)),
  (store_SmtProp y lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
|--
  EX (ccnt'_2: Z)  (pcnt'_2: Z)  (clist'_2: (@list (@list Z)))  (t_2: Z)  (v: Z)  (v_2: Z)  (v_3: Z)  (p_type: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (retval)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <= pcnt'_2) ”
  &&  “ ((-retval) <= pcnt'_2) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t_2 = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t_2 = 5) ”
  &&  “ (v_2 = (SmtPBID (op))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (0 = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_entail_wit_2 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (retval: Z) (clist'_2: (@list (@list Z))) (pcnt'_2: Z) (ccnt'_2: Z) (res_2: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (res_2)) = (prop2cnf_logic (rt) ((make_predata (clist') (pcnt') (ccnt')))))) (PreH2 : (retval = res_2)) (PreH3 : (res_2 <> 0)) (PreH4 : (res_2 <= pcnt'_2)) (PreH5 : ((-res_2) <= pcnt'_2)) (PreH6 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist')) + (4 * (SmtProp_size (rt)) ) ))) (PreH7 : (pcnt'_2 <= (pcnt' + (SmtProp_size (rt)) ))) (PreH8 : (pcnt' <= (39999 - (SmtProp_size (rt)) ))) (PreH9 : (pcnt <= pcnt')) (PreH10 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt')) (PreH11 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH12 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH13 : (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))) (PreH14 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH15 : (p1 <> 0)) (PreH16 : (p1 <= pcnt')) (PreH17 : ((-p1) <= pcnt')) (PreH18 : ((SmtProp_size (lt)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH20 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH21 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH22 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH23 : ((SmtProp_size (lt)) <= 10000)) (PreH24 : ((SmtProp_size (rt)) <= 10000)) (PreH25 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH26 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH27 : (prop = (SmtB (op) (lt) (rt)))) (PreH28 : (p <> 0)) (PreH29 : (t = (SmtPTID (prop)))) (PreH30 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH31 : ((SmtProp_size (prop)) <= 10000)) (PreH32 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH33 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH34 : (t = 5)) (PreH35 : (v_2 = (SmtPBID (op)))) (PreH36 : (p_type = (SmtPTID (prop)))) (PreH37 : (res = 0)),
  (store_SmtProp v_3 rt )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  EX (ccnt'_2_2: Z)  (pcnt'_2_2: Z)  (clist'_2_2: (@list (@list Z)))  (rt': smt_prop)  (clist'_1: (@list (@list Z)))  (pcnt'_1: Z)  (ccnt'_1: Z)  (lt': smt_prop)  (op': SmtPropBop)  (t': Z)  (v_4: Z)  (v_5: Z)  (v_6: Z)  (p_type_2: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist'_2_2) (pcnt'_2_2) (ccnt'_2_2))) (retval)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <= pcnt'_2_2) ”
  &&  “ ((-retval) <= pcnt'_2_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_6 = (SmtPBID (op'))) ”
  &&  “ (p_type_2 = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_4)
  **  (store_SmtProp v_4 rt' )
  **  (store_predata data clist'_2_2 pcnt'_2_2 ccnt'_2_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_5)
  **  (store_SmtProp v_5 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_6)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type_2)
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (p_type: Z) (res: Z) (retval: Z) (clist'_2: (@list (@list Z))) (pcnt'_2: Z) (ccnt'_2: Z) (res_2: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (res_2)) = (prop2cnf_logic (rt) ((make_predata (clist') (pcnt') (ccnt')))))) (PreH2 : (retval = res_2)) (PreH3 : (res_2 <> 0)) (PreH4 : (res_2 <= pcnt'_2)) (PreH5 : ((-res_2) <= pcnt'_2)) (PreH6 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist')) + (4 * (SmtProp_size (rt)) ) ))) (PreH7 : (pcnt'_2 <= (pcnt' + (SmtProp_size (rt)) ))) (PreH8 : (pcnt' <= (39999 - (SmtProp_size (rt)) ))) (PreH9 : (pcnt <= pcnt')) (PreH10 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt')) (PreH11 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH12 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH13 : (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))) (PreH14 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH15 : (p1 <> 0)) (PreH16 : (p1 <= pcnt')) (PreH17 : ((-p1) <= pcnt')) (PreH18 : ((SmtProp_size (lt)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH20 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH21 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH22 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH23 : ((SmtProp_size (lt)) <= 10000)) (PreH24 : ((SmtProp_size (rt)) <= 10000)) (PreH25 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH26 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH27 : (prop = (SmtB (op) (lt) (rt)))) (PreH28 : (p <> 0)) (PreH29 : (t = (SmtPTID (prop)))) (PreH30 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH31 : ((SmtProp_size (prop)) <= 10000)) (PreH32 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH33 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH34 : (t = 5)) (PreH35 : (v = (SmtPBID (op)))) (PreH36 : (p_type = (SmtPTID (prop)))) (PreH37 : (res = 0)),
  TT && emp 
|--
  EX (rt': smt_prop)  (clist'_1: (@list (@list Z)))  (pcnt'_1: Z)  (ccnt'_1: Z)  (lt': smt_prop)  (op': SmtPropBop) ,
  “ ((SmtPBID (op)) = (SmtPBID (op))) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (res_2)) = (prop2cnf_logic (rt) ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt)) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt)) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ ((SmtB (op) (lt) (rt)) = (SmtB (op) (lt) (rt))) ”
  &&  “ ((SmtPTID ((SmtB (op) (lt) (rt)))) = 5) ”
  &&  emp
).

Definition prop2cnf_entail_wit_3 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z) (retval: Z) (clist': (@list (@list Z))) (pcnt': Z) (ccnt': Z) (res: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res)) = (prop2cnf_logic (sub_prop) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : (retval = res)) (PreH3 : (res <> 0)) (PreH4 : (res <= pcnt')) (PreH5 : ((-res) <= pcnt')) (PreH6 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop)) ) ))) (PreH7 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop)) ))) (PreH8 : (pcnt <= (40000 - (SmtProp_size (sub_prop)) ))) (PreH9 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) ))) (PreH10 : ((SmtProp_size (sub_prop)) <= 10000)) (PreH11 : ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)) (PreH12 : (prop = (SmtU (op) (sub_prop)))) (PreH13 : (p <> 0)) (PreH14 : (t = (SmtPTID (prop)))) (PreH15 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH16 : ((SmtProp_size (prop)) <= 10000)) (PreH17 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH18 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH19 : (5 <> t)) (PreH20 : (6 = t)),
  (store_SmtProp y sub_prop )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
|--
  EX (ccnt'_2: Z)  (pcnt'_2: Z)  (clist'_2: (@list (@list Z)))  (sub_prop': smt_prop)  (op': SmtPropUop)  (t': Z)  (v: Z)  (v_2: Z)  (p_type: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (retval)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <= pcnt'_2) ”
  &&  “ ((-retval) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (0 = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_return_wit_1 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH2 : (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000)) (PreH3 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH4 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH5 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH6 : ((pcnt'_2 + 1 ) <> 0)) (PreH7 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH8 : (pcnt'_2 <= 39999)) (PreH9 : (data <> 0)) (PreH10 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH11 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH12 : (pcnt'_2 >= 0)) (PreH13 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH14 : (p2 <> 0)) (PreH15 : (p2 <= pcnt'_2)) (PreH16 : ((-p2) <= pcnt'_2)) (PreH17 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH18 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH19 : (pcnt <= pcnt'_1)) (PreH20 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH21 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH22 : (p1 <> 0)) (PreH23 : (p1 <= pcnt'_1)) (PreH24 : ((-p1) <= pcnt'_1)) (PreH25 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH26 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH27 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH28 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH29 : (prop = (SmtB (op') (lt') (rt')))) (PreH30 : (p <> 0)) (PreH31 : (t' = (SmtPTID (prop)))) (PreH32 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH33 : ((SmtProp_size (prop)) <= 10000)) (PreH34 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH35 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH36 : (t' = 5)) (PreH37 : (v_3 = (SmtPBID (op')))) (PreH38 : (p_type = (SmtPTID (prop)))) (PreH39 : (res = 0)),
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) ((pcnt'_2 + 1 )) (op'))) (clist'_2)) (pcnt'_2 + 1 ) (ccnt'_2 + (iff2cnf_length_binary (p1) (p2) ((pcnt'_2 + 1 )) (op')) ) )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z)  (res_2: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res_2)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((pcnt'_2 + 1 ) = res_2) ”
  &&  “ (res_2 <> 0) ”
  &&  “ (res_2 <= pcnt') ”
  &&  “ ((-res_2) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (p_type <= INT_MAX)) (PreH2 : (v_3 <= INT_MAX)) (PreH3 : (p_type >= INT_MIN)) (PreH4 : (v_3 >= INT_MIN)) (PreH5 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH6 : (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000)) (PreH7 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH8 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH9 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH10 : ((pcnt'_2 + 1 ) <> 0)) (PreH11 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH12 : (pcnt'_2 <= 39999)) (PreH13 : (data <> 0)) (PreH14 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH15 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH16 : (pcnt'_2 >= 0)) (PreH17 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH18 : (p2 <> 0)) (PreH19 : (p2 <= pcnt'_2)) (PreH20 : ((-p2) <= pcnt'_2)) (PreH21 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH22 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH23 : (pcnt <= pcnt'_1)) (PreH24 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH25 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH26 : (p1 <> 0)) (PreH27 : (p1 <= pcnt'_1)) (PreH28 : ((-p1) <= pcnt'_1)) (PreH29 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH30 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH31 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH32 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH33 : (prop = (SmtB (op') (lt') (rt')))) (PreH34 : (p <> 0)) (PreH35 : (t' = (SmtPTID (prop)))) (PreH36 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH37 : ((SmtProp_size (prop)) <= 10000)) (PreH38 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH39 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH40 : (t' = 5)) (PreH41 : (v_3 = (SmtPBID (op')))) (PreH42 : (p_type = (SmtPTID (prop)))) (PreH43 : (res = 0)),
  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) ((pcnt'_2 + 1 )) (op'))) (clist'_2)) (pcnt'_2 + 1 ) (ccnt'_2 + (iff2cnf_length_binary (p1) (p2) ((pcnt'_2 + 1 )) (op')) ) )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) ((pcnt'_2 + 1 ))) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ ((pcnt'_2 + 1 ) <= pcnt') ”
  &&  “ ((-(pcnt'_2 + 1 )) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )
).

Definition prop2cnf_return_wit_2 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH2 : (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000)) (PreH3 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH4 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH5 : (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 ))) (PreH6 : ((pcnt' + 1 ) <> 0)) (PreH7 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH8 : (pcnt' <= 39999)) (PreH9 : (data <> 0)) (PreH10 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH11 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH12 : (pcnt' >= 0)) (PreH13 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH14 : (p1 <> 0)) (PreH15 : (p1 <= pcnt')) (PreH16 : ((-p1) <= pcnt')) (PreH17 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH18 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH19 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH20 : (prop = (SmtU (op') (sub_prop')))) (PreH21 : (p <> 0)) (PreH22 : (t' = (SmtPTID (prop)))) (PreH23 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH24 : ((SmtProp_size (prop)) <= 10000)) (PreH25 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH26 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH27 : (t' <> 5)) (PreH28 : (t' = 6)) (PreH29 : (v_2 = (SmtPUID (op')))) (PreH30 : (p_type = (SmtPTID (prop)))) (PreH31 : (res = 0)),
  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p1) ((pcnt' + 1 )))) (clist')) (pcnt' + 1 ) (ccnt' + 2 ) )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  EX (clist'_2: (@list (@list Z)))  (pcnt'_2: Z)  (ccnt'_2: Z)  (res_2: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (res_2)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((pcnt' + 1 ) = res_2) ”
  &&  “ (res_2 <> 0) ”
  &&  “ (res_2 <= pcnt'_2) ”
  &&  “ ((-res_2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : (p_type <= INT_MAX)) (PreH2 : (v_2 <= INT_MAX)) (PreH3 : (p_type >= INT_MIN)) (PreH4 : (v_2 >= INT_MIN)) (PreH5 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH6 : (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000)) (PreH7 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH8 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH9 : (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 ))) (PreH10 : ((pcnt' + 1 ) <> 0)) (PreH11 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH12 : (pcnt' <= 39999)) (PreH13 : (data <> 0)) (PreH14 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH15 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH16 : (pcnt' >= 0)) (PreH17 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH18 : (p1 <> 0)) (PreH19 : (p1 <= pcnt')) (PreH20 : ((-p1) <= pcnt')) (PreH21 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH22 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH23 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH24 : (prop = (SmtU (op') (sub_prop')))) (PreH25 : (p <> 0)) (PreH26 : (t' = (SmtPTID (prop)))) (PreH27 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH28 : ((SmtProp_size (prop)) <= 10000)) (PreH29 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH30 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH31 : (t' <> 5)) (PreH32 : (t' = 6)) (PreH33 : (v_2 = (SmtPUID (op')))) (PreH34 : (p_type = (SmtPTID (prop)))) (PreH35 : (res = 0)),
  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p1) ((pcnt' + 1 )))) (clist')) (pcnt' + 1 ) (ccnt' + 2 ) )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  EX (clist'_2: (@list (@list Z)))  (pcnt'_2: Z)  (ccnt'_2: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) ((pcnt' + 1 ))) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ ((pcnt' + 1 ) <= pcnt'_2) ”
  &&  “ ((-(pcnt' + 1 )) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
).

Definition prop2cnf_return_wit_3 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z) (var: Z)  (PreH1 : (prop = (SmtV (var)))) (PreH2 : (var <> 0)) (PreH3 : (p <> 0)) (PreH4 : (t = (SmtPTID (prop)))) (PreH5 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH6 : ((SmtProp_size (prop)) <= 10000)) (PreH7 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH8 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH9 : (5 <> t)) (PreH10 : (6 <> t)) (PreH11 : (7 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Propvar")) # Int  |-> var)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z)  (res: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (var = res) ”
  &&  “ (res <> 0) ”
  &&  “ (res <= pcnt') ”
  &&  “ ((-res) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z) (var: Z)  (PreH1 : ((SmtPTID (prop)) <= INT_MAX)) (PreH2 : (var <= INT_MAX)) (PreH3 : ((SmtPTID (prop)) >= INT_MIN)) (PreH4 : (var >= INT_MIN)) (PreH5 : (prop = (SmtV (var)))) (PreH6 : (var <> 0)) (PreH7 : (p <> 0)) (PreH8 : (t = (SmtPTID (prop)))) (PreH9 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH10 : ((SmtProp_size (prop)) <= 10000)) (PreH11 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH12 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH13 : (5 <> t)) (PreH14 : (6 <> t)) (PreH15 : (7 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Propvar")) # Int  |-> var)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (var)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (var <> 0) ”
  &&  “ (var <= pcnt') ”
  &&  “ ((-var) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )
).

Definition prop2cnf_partial_solve_wit_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : ((SmtProp_size (prop)) <= 10000)) (PreH3 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH4 : (pcnt <= (40000 - (SmtProp_size (prop)) ))),
  (store_SmtProp p prop )
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_2 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((SmtPTID (prop)) = (SmtPTID (prop))) ”
  &&  “ ((SmtPTID (prop)) = 5) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_3 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z)  (PreH1 : (prop = (SmtB (op) (lt) (rt)))) (PreH2 : (p <> 0)) (PreH3 : (t = (SmtPTID (prop)))) (PreH4 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH5 : ((SmtProp_size (prop)) <= 10000)) (PreH6 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH7 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH8 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_4 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z)  (PreH1 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH3 : (prop = (SmtB (op) (lt) (rt)))) (PreH4 : (p <> 0)) (PreH5 : (t = (SmtPTID (prop)))) (PreH6 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH7 : ((SmtProp_size (prop)) <= 10000)) (PreH8 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH9 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH10 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_5 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z)  (PreH1 : ((SmtProp_size (lt)) <= 10000)) (PreH2 : ((SmtProp_size (rt)) <= 10000)) (PreH3 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH4 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH5 : (prop = (SmtB (op) (lt) (rt)))) (PreH6 : (p <> 0)) (PreH7 : (t = (SmtPTID (prop)))) (PreH8 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH9 : ((SmtProp_size (prop)) <= 10000)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH11 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH12 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_6 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH2 : ((SmtProp_size (lt)) <= 10000)) (PreH3 : ((SmtProp_size (rt)) <= 10000)) (PreH4 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH5 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH6 : (prop = (SmtB (op) (lt) (rt)))) (PreH7 : (p <> 0)) (PreH8 : (t = (SmtPTID (prop)))) (PreH9 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH10 : ((SmtProp_size (prop)) <= 10000)) (PreH11 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH12 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH13 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_7 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (y: Z) (z: Z) (t: Z)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH2 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH3 : ((SmtProp_size (lt)) <= 10000)) (PreH4 : ((SmtProp_size (rt)) <= 10000)) (PreH5 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH6 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH7 : (prop = (SmtB (op) (lt) (rt)))) (PreH8 : (p <> 0)) (PreH9 : (t = (SmtPTID (prop)))) (PreH10 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH11 : ((SmtProp_size (prop)) <= 10000)) (PreH12 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH13 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH14 : (5 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 = t) ”
  &&  (store_SmtProp y lt )
  **  (store_predata data clist pcnt ccnt )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
.

Definition prop2cnf_partial_solve_wit_8 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : (p1 <> 0)) (PreH3 : (p1 <= pcnt')) (PreH4 : ((-p1) <= pcnt')) (PreH5 : ((SmtProp_size (lt)) <= 10000)) (PreH6 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH7 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH8 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH9 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH10 : ((SmtProp_size (lt)) <= 10000)) (PreH11 : ((SmtProp_size (rt)) <= 10000)) (PreH12 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH13 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH14 : (prop = (SmtB (op) (lt) (rt)))) (PreH15 : (p <> 0)) (PreH16 : (t = (SmtPTID (prop)))) (PreH17 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH18 : ((SmtProp_size (prop)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH20 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH21 : (t = 5)) (PreH22 : (v_2 = (SmtPBID (op)))) (PreH23 : (p_type = (SmtPTID (prop)))) (PreH24 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t = 5) ”
  &&  “ (v_2 = (SmtPBID (op))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_9 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))) (PreH2 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH3 : (p1 <> 0)) (PreH4 : (p1 <= pcnt')) (PreH5 : ((-p1) <= pcnt')) (PreH6 : ((SmtProp_size (lt)) <= 10000)) (PreH7 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH8 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH9 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH10 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH11 : ((SmtProp_size (lt)) <= 10000)) (PreH12 : ((SmtProp_size (rt)) <= 10000)) (PreH13 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH14 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH15 : (prop = (SmtB (op) (lt) (rt)))) (PreH16 : (p <> 0)) (PreH17 : (t = (SmtPTID (prop)))) (PreH18 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH19 : ((SmtProp_size (prop)) <= 10000)) (PreH20 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH21 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH22 : (t = 5)) (PreH23 : (v_2 = (SmtPBID (op)))) (PreH24 : (p_type = (SmtPTID (prop)))) (PreH25 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t = 5) ”
  &&  “ (v_2 = (SmtPBID (op))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_10 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (pcnt <= pcnt')) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt')) (PreH3 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH4 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH5 : (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))) (PreH6 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH7 : (p1 <> 0)) (PreH8 : (p1 <= pcnt')) (PreH9 : ((-p1) <= pcnt')) (PreH10 : ((SmtProp_size (lt)) <= 10000)) (PreH11 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH12 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH13 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH14 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH15 : ((SmtProp_size (lt)) <= 10000)) (PreH16 : ((SmtProp_size (rt)) <= 10000)) (PreH17 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH18 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH19 : (prop = (SmtB (op) (lt) (rt)))) (PreH20 : (p <> 0)) (PreH21 : (t = (SmtPTID (prop)))) (PreH22 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH23 : ((SmtProp_size (prop)) <= 10000)) (PreH24 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH25 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH26 : (t = 5)) (PreH27 : (v_2 = (SmtPBID (op)))) (PreH28 : (p_type = (SmtPTID (prop)))) (PreH29 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (pcnt' <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (pcnt <= pcnt') ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt') ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t = 5) ”
  &&  “ (v_2 = (SmtPBID (op))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_11 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (t: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (pcnt' <= (39999 - (SmtProp_size (rt)) ))) (PreH2 : (pcnt <= pcnt')) (PreH3 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt')) (PreH4 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH5 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH6 : (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH8 : (p1 <> 0)) (PreH9 : (p1 <= pcnt')) (PreH10 : ((-p1) <= pcnt')) (PreH11 : ((SmtProp_size (lt)) <= 10000)) (PreH12 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH13 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH14 : (pcnt <= (40000 - (SmtProp_size (lt)) ))) (PreH15 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))) (PreH16 : ((SmtProp_size (lt)) <= 10000)) (PreH17 : ((SmtProp_size (rt)) <= 10000)) (PreH18 : ((prop_cnt_inf_SmtProp (lt)) <= pcnt)) (PreH19 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)) (PreH20 : (prop = (SmtB (op) (lt) (rt)))) (PreH21 : (p <> 0)) (PreH22 : (t = (SmtPTID (prop)))) (PreH23 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH24 : ((SmtProp_size (prop)) <= 10000)) (PreH25 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH26 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH27 : (t = 5)) (PreH28 : (v_2 = (SmtPBID (op)))) (PreH29 : (p_type = (SmtPTID (prop)))) (PreH30 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  (store_SmtProp v_3 rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt') ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  “ (pcnt' <= (40000 - (SmtProp_size (rt)) )) ”
  &&  “ (pcnt' <= (39999 - (SmtProp_size (rt)) )) ”
  &&  “ (pcnt <= pcnt') ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt') ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (lt)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t = 5) ”
  &&  “ (v_2 = (SmtPBID (op))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_SmtProp v_3 rt )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v lt )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_12 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH2 : (p2 <> 0)) (PreH3 : (p2 <= pcnt'_2)) (PreH4 : ((-p2) <= pcnt'_2)) (PreH5 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH6 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH7 : (pcnt <= pcnt'_1)) (PreH8 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH9 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH10 : (p1 <> 0)) (PreH11 : (p1 <= pcnt'_1)) (PreH12 : ((-p1) <= pcnt'_1)) (PreH13 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH14 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH15 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH16 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH17 : (prop = (SmtB (op') (lt') (rt')))) (PreH18 : (p <> 0)) (PreH19 : (t' = (SmtPTID (prop)))) (PreH20 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH21 : ((SmtProp_size (prop)) <= 10000)) (PreH22 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH23 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH24 : (t' = 5)) (PreH25 : (v_3 = (SmtPBID (op')))) (PreH26 : (p_type = (SmtPTID (prop)))) (PreH27 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_13 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH3 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH4 : (pcnt'_2 >= 0)) (PreH5 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH6 : (p2 <> 0)) (PreH7 : (p2 <= pcnt'_2)) (PreH8 : ((-p2) <= pcnt'_2)) (PreH9 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH10 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH11 : (pcnt <= pcnt'_1)) (PreH12 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH13 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH14 : (p1 <> 0)) (PreH15 : (p1 <= pcnt'_1)) (PreH16 : ((-p1) <= pcnt'_1)) (PreH17 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH18 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH19 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH20 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH21 : (prop = (SmtB (op') (lt') (rt')))) (PreH22 : (p <> 0)) (PreH23 : (t' = (SmtPTID (prop)))) (PreH24 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH25 : ((SmtProp_size (prop)) <= 10000)) (PreH26 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH27 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH28 : (t' = 5)) (PreH29 : (v_3 = (SmtPBID (op')))) (PreH30 : (p_type = (SmtPTID (prop)))) (PreH31 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_14 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt'_2 <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH5 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH6 : (pcnt'_2 >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH8 : (p2 <> 0)) (PreH9 : (p2 <= pcnt'_2)) (PreH10 : ((-p2) <= pcnt'_2)) (PreH11 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH12 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH13 : (pcnt <= pcnt'_1)) (PreH14 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH15 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH16 : (p1 <> 0)) (PreH17 : (p1 <= pcnt'_1)) (PreH18 : ((-p1) <= pcnt'_1)) (PreH19 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH20 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH21 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH22 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH23 : (prop = (SmtB (op') (lt') (rt')))) (PreH24 : (p <> 0)) (PreH25 : (t' = (SmtPTID (prop)))) (PreH26 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH27 : ((SmtProp_size (prop)) <= 10000)) (PreH28 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH29 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH30 : (t' = 5)) (PreH31 : (v_3 = (SmtPBID (op')))) (PreH32 : (p_type = (SmtPTID (prop)))) (PreH33 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (pcnt'_2 >= 0) ”
  &&  “ ((pcnt'_2 + 1 ) = (pcnt'_2 + 1 )) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_15 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : ((pcnt'_2 + 1 ) <> 0)) (PreH2 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH3 : (pcnt'_2 <= 39999)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH6 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH7 : (pcnt'_2 >= 0)) (PreH8 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH9 : (p2 <> 0)) (PreH10 : (p2 <= pcnt'_2)) (PreH11 : ((-p2) <= pcnt'_2)) (PreH12 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH13 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH14 : (pcnt <= pcnt'_1)) (PreH15 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH16 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH17 : (p1 <> 0)) (PreH18 : (p1 <= pcnt'_1)) (PreH19 : ((-p1) <= pcnt'_1)) (PreH20 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH21 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH22 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH23 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH24 : (prop = (SmtB (op') (lt') (rt')))) (PreH25 : (p <> 0)) (PreH26 : (t' = (SmtPTID (prop)))) (PreH27 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH28 : ((SmtProp_size (prop)) <= 10000)) (PreH29 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH30 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH31 : (t' = 5)) (PreH32 : (v_3 = (SmtPBID (op')))) (PreH33 : (p_type = (SmtPTID (prop)))) (PreH34 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_16 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : ((pcnt'_2 + 1 ) <> 0)) (PreH2 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH3 : (pcnt'_2 <= 39999)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH6 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH7 : (pcnt'_2 >= 0)) (PreH8 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH9 : (p2 <> 0)) (PreH10 : (p2 <= pcnt'_2)) (PreH11 : ((-p2) <= pcnt'_2)) (PreH12 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH13 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH14 : (pcnt <= pcnt'_1)) (PreH15 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH16 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH17 : (p1 <> 0)) (PreH18 : (p1 <= pcnt'_1)) (PreH19 : ((-p1) <= pcnt'_1)) (PreH20 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH21 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH22 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH23 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH24 : (prop = (SmtB (op') (lt') (rt')))) (PreH25 : (p <> 0)) (PreH26 : (t' = (SmtPTID (prop)))) (PreH27 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH28 : ((SmtProp_size (prop)) <= 10000)) (PreH29 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH30 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH31 : (t' = 5)) (PreH32 : (v_3 = (SmtPBID (op')))) (PreH33 : (p_type = (SmtPTID (prop)))) (PreH34 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_17 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH2 : ((pcnt'_2 + 1 ) <> 0)) (PreH3 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH4 : (pcnt'_2 <= 39999)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH7 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH8 : (pcnt'_2 >= 0)) (PreH9 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH10 : (p2 <> 0)) (PreH11 : (p2 <= pcnt'_2)) (PreH12 : ((-p2) <= pcnt'_2)) (PreH13 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH14 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH15 : (pcnt <= pcnt'_1)) (PreH16 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH17 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH18 : (p1 <> 0)) (PreH19 : (p1 <= pcnt'_1)) (PreH20 : ((-p1) <= pcnt'_1)) (PreH21 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH22 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH23 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH24 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH25 : (prop = (SmtB (op') (lt') (rt')))) (PreH26 : (p <> 0)) (PreH27 : (t' = (SmtPTID (prop)))) (PreH28 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH29 : ((SmtProp_size (prop)) <= 10000)) (PreH30 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH31 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH32 : (t' = 5)) (PreH33 : (v_3 = (SmtPBID (op')))) (PreH34 : (p_type = (SmtPTID (prop)))) (PreH35 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_18 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH2 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH3 : ((pcnt'_2 + 1 ) <> 0)) (PreH4 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH5 : (pcnt'_2 <= 39999)) (PreH6 : (data <> 0)) (PreH7 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH8 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH9 : (pcnt'_2 >= 0)) (PreH10 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH11 : (p2 <> 0)) (PreH12 : (p2 <= pcnt'_2)) (PreH13 : ((-p2) <= pcnt'_2)) (PreH14 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH15 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH16 : (pcnt <= pcnt'_1)) (PreH17 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH18 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH19 : (p1 <> 0)) (PreH20 : (p1 <= pcnt'_1)) (PreH21 : ((-p1) <= pcnt'_1)) (PreH22 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH23 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH24 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH25 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH26 : (prop = (SmtB (op') (lt') (rt')))) (PreH27 : (p <> 0)) (PreH28 : (t' = (SmtPTID (prop)))) (PreH29 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH30 : ((SmtProp_size (prop)) <= 10000)) (PreH31 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH32 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH33 : (t' = 5)) (PreH34 : (v_3 = (SmtPBID (op')))) (PreH35 : (p_type = (SmtPTID (prop)))) (PreH36 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_19_pure :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH2 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH3 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH4 : ((pcnt'_2 + 1 ) <> 0)) (PreH5 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH6 : (pcnt'_2 <= 39999)) (PreH7 : (data <> 0)) (PreH8 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH9 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH10 : (pcnt'_2 >= 0)) (PreH11 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH12 : (p2 <> 0)) (PreH13 : (p2 <= pcnt'_2)) (PreH14 : ((-p2) <= pcnt'_2)) (PreH15 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH16 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH17 : (pcnt <= pcnt'_1)) (PreH18 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH19 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH20 : (p1 <> 0)) (PreH21 : (p1 <= pcnt'_1)) (PreH22 : ((-p1) <= pcnt'_1)) (PreH23 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH24 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH25 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH26 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH27 : (prop = (SmtB (op') (lt') (rt')))) (PreH28 : (p <> 0)) (PreH29 : (t' = (SmtPTID (prop)))) (PreH30 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH31 : ((SmtProp_size (prop)) <= 10000)) (PreH32 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH33 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH34 : (t' = 5)) (PreH35 : (v_3 = (SmtPBID (op')))) (PreH36 : (p_type = (SmtPTID (prop)))) (PreH37 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((( &( "res" ) )) # Int  |-> (pcnt'_2 + 1 ))
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((-p1) <= (pcnt'_2 + 1 )) ”
  &&  “ (p1 <= (pcnt'_2 + 1 )) ”
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (p_type <= INT_MAX)) (PreH2 : (v_3 <= INT_MAX)) (PreH3 : (p1 <= INT_MAX)) (PreH4 : (p2 <= INT_MAX)) (PreH5 : ((pcnt'_2 + 1 ) <= INT_MAX)) (PreH6 : (p_type >= INT_MIN)) (PreH7 : (v_3 >= INT_MIN)) (PreH8 : (p1 >= INT_MIN)) (PreH9 : (p2 >= INT_MIN)) (PreH10 : ((pcnt'_2 + 1 ) >= INT_MIN)) (PreH11 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH12 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH13 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH14 : ((pcnt'_2 + 1 ) <> 0)) (PreH15 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH16 : (pcnt'_2 <= 39999)) (PreH17 : (data <> 0)) (PreH18 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH19 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH20 : (pcnt'_2 >= 0)) (PreH21 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH22 : (p2 <> 0)) (PreH23 : (p2 <= pcnt'_2)) (PreH24 : ((-p2) <= pcnt'_2)) (PreH25 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH26 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH27 : (pcnt <= pcnt'_1)) (PreH28 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH29 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH30 : (p1 <> 0)) (PreH31 : (p1 <= pcnt'_1)) (PreH32 : ((-p1) <= pcnt'_1)) (PreH33 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH34 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH35 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH36 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH37 : (prop = (SmtB (op') (lt') (rt')))) (PreH38 : (p <> 0)) (PreH39 : (t' = (SmtPTID (prop)))) (PreH40 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH41 : ((SmtProp_size (prop)) <= 10000)) (PreH42 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH43 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH44 : (t' = 5)) (PreH45 : (v_3 = (SmtPBID (op')))) (PreH46 : (p_type = (SmtPTID (prop)))) (PreH47 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((( &( "res" ) )) # Int  |-> (pcnt'_2 + 1 ))
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (p1 <= (pcnt'_2 + 1 )) ”
  &&  “ ((-p1) <= (pcnt'_2 + 1 )) ”
).

Definition prop2cnf_partial_solve_wit_19_pure_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (p_type <= INT_MAX)) (PreH2 : (v_3 <= INT_MAX)) (PreH3 : (p1 <= INT_MAX)) (PreH4 : (p2 <= INT_MAX)) (PreH5 : ((pcnt'_2 + 1 ) <= INT_MAX)) (PreH6 : (p_type >= INT_MIN)) (PreH7 : (v_3 >= INT_MIN)) (PreH8 : (p1 >= INT_MIN)) (PreH9 : (p2 >= INT_MIN)) (PreH10 : ((pcnt'_2 + 1 ) >= INT_MIN)) (PreH11 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH12 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH13 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH14 : ((pcnt'_2 + 1 ) <> 0)) (PreH15 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH16 : (pcnt'_2 <= 39999)) (PreH17 : (data <> 0)) (PreH18 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH19 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH20 : (pcnt'_2 >= 0)) (PreH21 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH22 : (p2 <> 0)) (PreH23 : (p2 <= pcnt'_2)) (PreH24 : ((-p2) <= pcnt'_2)) (PreH25 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH26 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH27 : (pcnt <= pcnt'_1)) (PreH28 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH29 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH30 : (p1 <> 0)) (PreH31 : (p1 <= pcnt'_1)) (PreH32 : ((-p1) <= pcnt'_1)) (PreH33 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH34 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH35 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH36 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH37 : (prop = (SmtB (op') (lt') (rt')))) (PreH38 : (p <> 0)) (PreH39 : (t' = (SmtPTID (prop)))) (PreH40 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH41 : ((SmtProp_size (prop)) <= 10000)) (PreH42 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH43 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH44 : (t' = 5)) (PreH45 : (v_3 = (SmtPBID (op')))) (PreH46 : (p_type = (SmtPTID (prop)))) (PreH47 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((( &( "res" ) )) # Int  |-> (pcnt'_2 + 1 ))
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (p1 <= (pcnt'_2 + 1 )) ”
.

Definition prop2cnf_partial_solve_wit_19_pure_split_goal_2 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (p_type <= INT_MAX)) (PreH2 : (v_3 <= INT_MAX)) (PreH3 : (p1 <= INT_MAX)) (PreH4 : (p2 <= INT_MAX)) (PreH5 : ((pcnt'_2 + 1 ) <= INT_MAX)) (PreH6 : (p_type >= INT_MIN)) (PreH7 : (v_3 >= INT_MIN)) (PreH8 : (p1 >= INT_MIN)) (PreH9 : (p2 >= INT_MIN)) (PreH10 : ((pcnt'_2 + 1 ) >= INT_MIN)) (PreH11 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH12 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH13 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH14 : ((pcnt'_2 + 1 ) <> 0)) (PreH15 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH16 : (pcnt'_2 <= 39999)) (PreH17 : (data <> 0)) (PreH18 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH19 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH20 : (pcnt'_2 >= 0)) (PreH21 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH22 : (p2 <> 0)) (PreH23 : (p2 <= pcnt'_2)) (PreH24 : ((-p2) <= pcnt'_2)) (PreH25 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH26 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH27 : (pcnt <= pcnt'_1)) (PreH28 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH29 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH30 : (p1 <> 0)) (PreH31 : (p1 <= pcnt'_1)) (PreH32 : ((-p1) <= pcnt'_1)) (PreH33 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH34 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH35 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH36 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH37 : (prop = (SmtB (op') (lt') (rt')))) (PreH38 : (p <> 0)) (PreH39 : (t' = (SmtPTID (prop)))) (PreH40 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH41 : ((SmtProp_size (prop)) <= 10000)) (PreH42 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH43 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH44 : (t' = 5)) (PreH45 : (v_3 = (SmtPBID (op')))) (PreH46 : (p_type = (SmtPTID (prop)))) (PreH47 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((( &( "res" ) )) # Int  |-> (pcnt'_2 + 1 ))
  **  ((( &( "p2" ) )) # Int  |-> p2)
  **  ((( &( "p1" ) )) # Int  |-> p1)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((-p1) <= (pcnt'_2 + 1 )) ”
.

Definition prop2cnf_partial_solve_wit_19_aux :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (pcnt'_1: Z) (ccnt'_1: Z) (lt': smt_prop) (op': SmtPropBop) (t': Z) (p2: Z) (p1: Z) (v: Z) (v_2: Z) (v_3: Z) (p_type: Z) (res: Z)  (PreH1 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH2 : (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH3 : (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 ))) (PreH4 : ((pcnt'_2 + 1 ) <> 0)) (PreH5 : (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH6 : (pcnt'_2 <= 39999)) (PreH7 : (data <> 0)) (PreH8 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH9 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)) (PreH10 : (pcnt'_2 >= 0)) (PreH11 : ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1)))))) (PreH12 : (p2 <> 0)) (PreH13 : (p2 <= pcnt'_2)) (PreH14 : ((-p2) <= pcnt'_2)) (PreH15 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH16 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH17 : (pcnt <= pcnt'_1)) (PreH18 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1)) (PreH19 : ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH20 : (p1 <> 0)) (PreH21 : (p1 <= pcnt'_1)) (PreH22 : ((-p1) <= pcnt'_1)) (PreH23 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH24 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH25 : ((prop_cnt_inf_SmtProp (lt')) <= pcnt)) (PreH26 : ((prop_cnt_inf_SmtProp (rt')) <= pcnt)) (PreH27 : (prop = (SmtB (op') (lt') (rt')))) (PreH28 : (p <> 0)) (PreH29 : (t' = (SmtPTID (prop)))) (PreH30 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH31 : ((SmtProp_size (prop)) <= 10000)) (PreH32 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH33 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH34 : (t' = 5)) (PreH35 : (v_3 = (SmtPBID (op')))) (PreH36 : (p_type = (SmtPTID (prop)))) (PreH37 : (res = 0)),
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (p1 <= (pcnt'_2 + 1 )) ”
  &&  “ (p2 <= (pcnt'_2 + 1 )) ”
  &&  “ ((pcnt'_2 + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  “ ((-p1) <= (pcnt'_2 + 1 )) ”
  &&  “ ((-p2) <= (pcnt'_2 + 1 )) ”
  &&  “ ((-(pcnt'_2 + 1 )) <= (pcnt'_2 + 1 )) ”
  &&  “ (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000) ”
  &&  “ ((pcnt'_2 + 1 ) <= 40000) ”
  &&  “ (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  “ ((pcnt'_2 + 1 ) <> 0) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_2) (pcnt'_2) (ccnt'_2))) (p2)) = (prop2cnf_logic (rt') ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))))) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p2 <= pcnt'_2) ”
  &&  “ ((-p2) <= pcnt'_2) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) )) ”
  &&  “ (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) )) ”
  &&  “ (pcnt <= pcnt'_1) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt'_1) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist'_1) (pcnt'_1) (ccnt'_1))) (p1)) = (prop2cnf_logic (lt') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt'_1) ”
  &&  “ ((-p1) <= pcnt'_1) ”
  &&  “ (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) )) ”
  &&  “ (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt')) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt')) <= pcnt) ”
  &&  “ (prop = (SmtB (op') (lt') (rt'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' = 5) ”
  &&  “ (v_3 = (SmtPBID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> v)
  **  (store_SmtProp v rt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> v_2)
  **  (store_SmtProp v_2 lt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> v_3)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_19 := prop2cnf_partial_solve_wit_19_pure -> prop2cnf_partial_solve_wit_19_aux.

Definition prop2cnf_partial_solve_wit_20 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((SmtPTID (prop)) = (SmtPTID (prop))) ”
  &&  “ ((SmtPTID (prop)) = 6) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_21 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z)  (PreH1 : (prop = (SmtU (op) (sub_prop)))) (PreH2 : (p <> 0)) (PreH3 : (t = (SmtPTID (prop)))) (PreH4 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH5 : ((SmtProp_size (prop)) <= 10000)) (PreH6 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH7 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH8 : (5 <> t)) (PreH9 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_22 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z)  (PreH1 : ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)) (PreH2 : (prop = (SmtU (op) (sub_prop)))) (PreH3 : (p <> 0)) (PreH4 : (t = (SmtPTID (prop)))) (PreH5 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH6 : ((SmtProp_size (prop)) <= 10000)) (PreH7 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH8 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH9 : (5 <> t)) (PreH10 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_23 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z)  (PreH1 : ((SmtProp_size (sub_prop)) <= 10000)) (PreH2 : ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)) (PreH3 : (prop = (SmtU (op) (sub_prop)))) (PreH4 : (p <> 0)) (PreH5 : (t = (SmtPTID (prop)))) (PreH6 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH7 : ((SmtProp_size (prop)) <= 10000)) (PreH8 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH9 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH10 : (5 <> t)) (PreH11 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_24 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) ))) (PreH2 : ((SmtProp_size (sub_prop)) <= 10000)) (PreH3 : ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)) (PreH4 : (prop = (SmtU (op) (sub_prop)))) (PreH5 : (p <> 0)) (PreH6 : (t = (SmtPTID (prop)))) (PreH7 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH8 : ((SmtProp_size (prop)) <= 10000)) (PreH9 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH10 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH11 : (5 <> t)) (PreH12 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) )) ”
  &&  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_partial_solve_wit_25 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (y: Z) (t: Z)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (sub_prop)) ))) (PreH2 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) ))) (PreH3 : ((SmtProp_size (sub_prop)) <= 10000)) (PreH4 : ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)) (PreH5 : (prop = (SmtU (op) (sub_prop)))) (PreH6 : (p <> 0)) (PreH7 : (t = (SmtPTID (prop)))) (PreH8 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH9 : ((SmtProp_size (prop)) <= 10000)) (PreH10 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH11 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH12 : (5 <> t)) (PreH13 : (6 = t)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_predata data clist pcnt ccnt )
|--
  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (sub_prop)) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (sub_prop)) )) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) )) ”
  &&  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 = t) ”
  &&  (store_SmtProp y sub_prop )
  **  (store_predata data clist pcnt ccnt )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
.

Definition prop2cnf_partial_solve_wit_26 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : (p1 <> 0)) (PreH3 : (p1 <= pcnt')) (PreH4 : ((-p1) <= pcnt')) (PreH5 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH6 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH7 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH8 : (prop = (SmtU (op') (sub_prop')))) (PreH9 : (p <> 0)) (PreH10 : (t' = (SmtPTID (prop)))) (PreH11 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH12 : ((SmtProp_size (prop)) <= 10000)) (PreH13 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH14 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH15 : (t' <> 5)) (PreH16 : (t' = 6)) (PreH17 : (v_2 = (SmtPUID (op')))) (PreH18 : (p_type = (SmtPTID (prop)))) (PreH19 : (res = 0)),
  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist' pcnt' ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_27 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH3 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH4 : (pcnt' >= 0)) (PreH5 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH6 : (p1 <> 0)) (PreH7 : (p1 <= pcnt')) (PreH8 : ((-p1) <= pcnt')) (PreH9 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH10 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH11 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH12 : (prop = (SmtU (op') (sub_prop')))) (PreH13 : (p <> 0)) (PreH14 : (t' = (SmtPTID (prop)))) (PreH15 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH16 : ((SmtProp_size (prop)) <= 10000)) (PreH17 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH18 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH19 : (t' <> 5)) (PreH20 : (t' = 6)) (PreH21 : (v_2 = (SmtPUID (op')))) (PreH22 : (p_type = (SmtPTID (prop)))) (PreH23 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_28 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH2 : (pcnt' <= 39999)) (PreH3 : (data <> 0)) (PreH4 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH5 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH6 : (pcnt' >= 0)) (PreH7 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH8 : (p1 <> 0)) (PreH9 : (p1 <= pcnt')) (PreH10 : ((-p1) <= pcnt')) (PreH11 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH12 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH13 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH14 : (prop = (SmtU (op') (sub_prop')))) (PreH15 : (p <> 0)) (PreH16 : (t' = (SmtPTID (prop)))) (PreH17 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH18 : ((SmtProp_size (prop)) <= 10000)) (PreH19 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH20 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH21 : (t' <> 5)) (PreH22 : (t' = 6)) (PreH23 : (v_2 = (SmtPUID (op')))) (PreH24 : (p_type = (SmtPTID (prop)))) (PreH25 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (pcnt' >= 0) ”
  &&  “ ((pcnt' + 1 ) = (pcnt' + 1 )) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_29 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z) (y'': Z)  (PreH1 : ((pcnt' + 1 ) <> 0)) (PreH2 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH3 : (pcnt' <= 39999)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH6 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH7 : (pcnt' >= 0)) (PreH8 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH9 : (p1 <> 0)) (PreH10 : (p1 <= pcnt')) (PreH11 : ((-p1) <= pcnt')) (PreH12 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH13 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH14 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH15 : (prop = (SmtU (op') (sub_prop')))) (PreH16 : (p <> 0)) (PreH17 : (t' = (SmtPTID (prop)))) (PreH18 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH19 : ((SmtProp_size (prop)) <= 10000)) (PreH20 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH21 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH22 : (t' <> 5)) (PreH23 : (t' = 6)) (PreH24 : (v_2 = (SmtPUID (op')))) (PreH25 : (p_type = (SmtPTID (prop)))) (PreH26 : (res = 0)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_30 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : ((pcnt' + 1 ) <> 0)) (PreH2 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH3 : (pcnt' <= 39999)) (PreH4 : (data <> 0)) (PreH5 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH6 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH7 : (pcnt' >= 0)) (PreH8 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH9 : (p1 <> 0)) (PreH10 : (p1 <= pcnt')) (PreH11 : ((-p1) <= pcnt')) (PreH12 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH13 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH14 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH15 : (prop = (SmtU (op') (sub_prop')))) (PreH16 : (p <> 0)) (PreH17 : (t' = (SmtPTID (prop)))) (PreH18 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH19 : ((SmtProp_size (prop)) <= 10000)) (PreH20 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH21 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH22 : (t' <> 5)) (PreH23 : (t' = 6)) (PreH24 : (v_2 = (SmtPUID (op')))) (PreH25 : (p_type = (SmtPTID (prop)))) (PreH26 : (res = 0)),
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_31 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 ))) (PreH2 : ((pcnt' + 1 ) <> 0)) (PreH3 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH4 : (pcnt' <= 39999)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH7 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH8 : (pcnt' >= 0)) (PreH9 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH10 : (p1 <> 0)) (PreH11 : (p1 <= pcnt')) (PreH12 : ((-p1) <= pcnt')) (PreH13 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH14 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH15 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH16 : (prop = (SmtU (op') (sub_prop')))) (PreH17 : (p <> 0)) (PreH18 : (t' = (SmtPTID (prop)))) (PreH19 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH20 : ((SmtProp_size (prop)) <= 10000)) (PreH21 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH22 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH23 : (t' <> 5)) (PreH24 : (t' = 6)) (PreH25 : (v_2 = (SmtPUID (op')))) (PreH26 : (p_type = (SmtPTID (prop)))) (PreH27 : (res = 0)),
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 )) ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_32 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH2 : (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 ))) (PreH3 : ((pcnt' + 1 ) <> 0)) (PreH4 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH5 : (pcnt' <= 39999)) (PreH6 : (data <> 0)) (PreH7 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH8 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH9 : (pcnt' >= 0)) (PreH10 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH11 : (p1 <> 0)) (PreH12 : (p1 <= pcnt')) (PreH13 : ((-p1) <= pcnt')) (PreH14 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH15 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH16 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH17 : (prop = (SmtU (op') (sub_prop')))) (PreH18 : (p <> 0)) (PreH19 : (t' = (SmtPTID (prop)))) (PreH20 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH21 : ((SmtProp_size (prop)) <= 10000)) (PreH22 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH23 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH24 : (t' <> 5)) (PreH25 : (t' = 6)) (PreH26 : (v_2 = (SmtPUID (op')))) (PreH27 : (p_type = (SmtPTID (prop)))) (PreH28 : (res = 0)),
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 )) ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_33 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (t': Z) (p1: Z) (v: Z) (v_2: Z) (p_type: Z) (res: Z)  (PreH1 : (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996)) (PreH2 : (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))) (PreH3 : (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 ))) (PreH4 : ((pcnt' + 1 ) <> 0)) (PreH5 : (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))) (PreH6 : (pcnt' <= 39999)) (PreH7 : (data <> 0)) (PreH8 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH9 : ((prop_cnt_inf (clist')) <= pcnt')) (PreH10 : (pcnt' >= 0)) (PreH11 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt)))))) (PreH12 : (p1 <> 0)) (PreH13 : (p1 <= pcnt')) (PreH14 : ((-p1) <= pcnt')) (PreH15 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH16 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH17 : ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt)) (PreH18 : (prop = (SmtU (op') (sub_prop')))) (PreH19 : (p <> 0)) (PreH20 : (t' = (SmtPTID (prop)))) (PreH21 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH22 : ((SmtProp_size (prop)) <= 10000)) (PreH23 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH24 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH25 : (t' <> 5)) (PreH26 : (t' = 6)) (PreH27 : (v_2 = (SmtPUID (op')))) (PreH28 : (p_type = (SmtPTID (prop)))) (PreH29 : (res = 0)),
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
|--
  “ (p1 <> 0) ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 )) ”
  &&  “ (p1 <= (pcnt' + 1 )) ”
  &&  “ ((pcnt' + 1 ) <= (pcnt' + 1 )) ”
  &&  “ ((-p1) <= (pcnt' + 1 )) ”
  &&  “ ((-(pcnt' + 1 )) <= (pcnt' + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ) <= 40000) ”
  &&  “ ((pcnt' + 1 ) <= 40000) ”
  &&  “ (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996) ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  “ (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 )) ”
  &&  “ ((pcnt' + 1 ) <> 0) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (sub_prop') ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p1 <= pcnt') ”
  &&  “ ((-p1) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) )) ”
  &&  “ ((prop_cnt_inf_SmtProp (sub_prop')) <= pcnt) ”
  &&  “ (prop = (SmtU (op') (sub_prop'))) ”
  &&  “ (p <> 0) ”
  &&  “ (t' = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (t' <> 5) ”
  &&  “ (t' = 6) ”
  &&  “ (v_2 = (SmtPUID (op'))) ”
  &&  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (res = 0) ”
  &&  (store_predata data clist' (pcnt' + 1 ) ccnt' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> v)
  **  (store_SmtProp v sub_prop' )
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> v_2)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
.

Definition prop2cnf_partial_solve_wit_34 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (p: Z) (data: Z) (t: Z)  (PreH1 : (t = (SmtPTID (prop)))) (PreH2 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH3 : ((SmtProp_size (prop)) <= 10000)) (PreH4 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH5 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH6 : (5 <> t)) (PreH7 : (6 <> t)) (PreH8 : (7 = t)),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
|--
  “ (7 = 7) ”
  &&  “ (7 = (SmtPTID (prop))) ”
  &&  “ (t = (SmtPTID (prop))) ”
  &&  “ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  “ (5 <> t) ”
  &&  “ (6 <> t) ”
  &&  “ (7 = t) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> 7)
  **  (store_SmtProp' p prop )
  **  (store_predata data clist pcnt ccnt )
.

Definition prop2cnf_which_implies_wit_1 :=
(
forall (prop: smt_prop) (p: Z) ,
  (store_SmtProp p prop )
|--
  EX (t: Z) ,
  “ (t = (SmtPTID (prop))) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> t)
  **  (store_SmtProp' p prop )
) \/
(
forall (prop: smt_prop) (p: Z) ,
  (store_SmtProp p prop )
|--
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_SmtProp' p prop )
).

Definition prop2cnf_which_implies_wit_1_split_goal_spatial :=
forall (prop: smt_prop) (p: Z) ,
  (store_SmtProp p prop )
|--
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
  **  (store_SmtProp' p prop )
.

Definition prop2cnf_which_implies_wit_2 :=
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = (SmtPTID (prop)))) (PreH2 : (p_type = 5)),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  (store_SmtProp' p prop )
|--
  EX (op: SmtPropBop)  (lt: smt_prop)  (rt: smt_prop)  (y: Z)  (z: Z) ,
  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
) \/
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = (SmtPTID (prop)))) (PreH2 : (p_type = 5)),
  (store_SmtProp' p prop )
|--
  EX (op: SmtPropBop)  (lt: smt_prop)  (rt: smt_prop)  (y: Z)  (z: Z) ,
  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (prop = (SmtB (op) (lt) (rt))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "op")) # Int  |-> (SmtPBID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Binary_prop" .ₛ "prop2")) # Ptr  |-> z)
  **  (store_SmtProp y lt )
  **  (store_SmtProp z rt )
).

Definition prop2cnf_which_implies_wit_3 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  “ ((prop_cnt_inf_SmtProp (lt)) <= pcnt) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_3_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  ((prop_cnt_inf_SmtProp (rt)) <= pcnt)
.

Definition prop2cnf_which_implies_wit_3_split_goal_2 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  ((prop_cnt_inf_SmtProp (lt)) <= pcnt)
.

Definition prop2cnf_which_implies_wit_4 :=
(
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ ((SmtProp_size (rt)) <= 10000) ”
  &&  “ ((SmtProp_size (lt)) <= 10000) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_4_split_goal_1 :=
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  ((SmtProp_size (rt)) <= 10000)
.

Definition prop2cnf_which_implies_wit_4_split_goal_2 :=
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  ((SmtProp_size (lt)) <= 10000)
.

Definition prop2cnf_which_implies_wit_5 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_5_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (lt)) ) ))
.

Definition prop2cnf_which_implies_wit_6 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (pcnt <= (40000 - (SmtProp_size (lt)) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_6_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtB (op) (lt) (rt)))),
  (pcnt <= (40000 - (SmtProp_size (lt)) ))
.

Definition prop2cnf_which_implies_wit_7 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist': (@list (@list Z)))  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist': (@list (@list Z)))  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_7_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist': (@list (@list Z)))  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt)) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  (((@Zlength (@list Z)) (clist')) <= (40000 - (4 * (SmtProp_size (rt)) ) ))
.

Definition prop2cnf_which_implies_wit_8 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (p1: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)),
  TT && emp 
|--
  “ (pcnt <= pcnt') ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt') ”
  &&  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (p1: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)),
  TT && emp 
|--
  “ ((prop_cnt_inf_SmtProp (rt)) <= pcnt') ”
  &&  “ (pcnt <= pcnt') ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_8_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (p1: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)),
  ((prop_cnt_inf_SmtProp (rt)) <= pcnt')
.

Definition prop2cnf_which_implies_wit_8_split_goal_2 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (pcnt: Z) (ccnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (p1: Z)  (PreH1 : ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (p1)) = (prop2cnf_logic (lt) ((make_predata (clist) (pcnt) (ccnt)))))) (PreH2 : ((prop_cnt_inf_SmtProp (rt)) <= pcnt)),
  (pcnt <= pcnt')
.

Definition prop2cnf_which_implies_wit_9 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt': Z)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (pcnt' <= (39999 - (SmtProp_size (rt)) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt': Z)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  TT && emp 
|--
  “ (pcnt' <= (39999 - (SmtProp_size (rt)) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_9_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt': Z)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (lt)) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtB (op) (lt) (rt)))),
  (pcnt' <= (39999 - (SmtProp_size (rt)) ))
.

Definition prop2cnf_which_implies_wit_10 :=
(
forall (prop: smt_prop) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) ,
  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
|--
  EX (y'': Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
) \/
(
forall (prop: smt_prop) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) ,
  (store_predata data clist'_2 pcnt'_2 ccnt'_2 )
|--
  EX (y'': Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2) ”
  &&  “ ((prop_cnt_inf (clist'_2)) <= pcnt'_2) ”
  &&  “ (pcnt'_2 >= 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt'_2)
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
).

Definition prop2cnf_which_implies_wit_11 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (rt': smt_prop) (pcnt'_1: Z) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH2 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH3 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH4 : (prop = (SmtB (op') (lt') (rt')))),
  TT && emp 
|--
  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt'_2 <= 39999) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (rt': smt_prop) (pcnt'_1: Z) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH2 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH3 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH4 : (prop = (SmtB (op') (lt') (rt')))),
  TT && emp 
|--
  “ (pcnt'_2 <= 39999) ”
  &&  “ (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_11_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (rt': smt_prop) (pcnt'_1: Z) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH2 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH3 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH4 : (prop = (SmtB (op') (lt') (rt')))),
  (pcnt'_2 <= 39999)
.

Definition prop2cnf_which_implies_wit_11_split_goal_2 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (rt': smt_prop) (pcnt'_1: Z) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (pcnt'_2 <= (pcnt'_1 + (SmtProp_size (rt')) ))) (PreH2 : (pcnt'_1 <= (pcnt + (SmtProp_size (lt')) ))) (PreH3 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH4 : (prop = (SmtB (op') (lt') (rt')))),
  (pcnt'_2 <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))
.

Definition prop2cnf_which_implies_wit_12 :=
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) (res: Z)  (PreH1 : (pcnt'_2 >= 0)) (PreH2 : (res = (pcnt'_2 + 1 ))),
  TT && emp 
|--
  “ (res <> 0) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_13 :=
(
forall (prop: smt_prop) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) (y'': Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH3 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
|--
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
) \/
(
forall (prop: smt_prop) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) (y'': Z)  (PreH1 : (ccnt'_2 <= INT_MAX)) (PreH2 : ((pcnt'_2 + 1 ) <= INT_MAX)) (PreH3 : (ccnt'_2 >= INT_MIN)) (PreH4 : ((pcnt'_2 + 1 ) >= INT_MIN)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH7 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
|--
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
).

Definition prop2cnf_which_implies_wit_13_split_goal_spatial :=
forall (prop: smt_prop) (data: Z) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (ccnt'_2: Z) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop) (y'': Z)  (PreH1 : (ccnt'_2 <= INT_MAX)) (PreH2 : ((pcnt'_2 + 1 ) <= INT_MAX)) (PreH3 : (ccnt'_2 >= INT_MIN)) (PreH4 : ((pcnt'_2 + 1 ) >= INT_MIN)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist'_2)) = ccnt'_2)) (PreH7 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt'_2 + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt'_2)
  **  (sll_cnf_list y'' clist'_2 )
|--
  (store_predata data clist'_2 (pcnt'_2 + 1 ) ccnt'_2 )
.

Definition prop2cnf_which_implies_wit_14 :=
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (pcnt'_2: Z) (clist'_2: (@list (@list Z))) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : ((prop_cnt_inf (clist'_2)) <= pcnt'_2)),
  TT && emp 
|--
  “ (((prop_cnt_inf (clist'_2)) + 1 ) <= (pcnt'_2 + 1 )) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_15 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH3 : (prop = (SmtB (op') (lt') (rt')))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH3 : (prop = (SmtB (op') (lt') (rt')))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_15_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (clist'_2: (@list (@list Z))) (rt': smt_prop) (clist'_1: (@list (@list Z))) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : (((@Zlength (@list Z)) (clist'_2)) <= (((@Zlength (@list Z)) (clist'_1)) + (4 * (SmtProp_size (rt')) ) ))) (PreH2 : (((@Zlength (@list Z)) (clist'_1)) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (lt')) ) ))) (PreH3 : (prop = (SmtB (op') (lt') (rt')))),
  (((@Zlength (@list Z)) (clist'_2)) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))
.

Definition prop2cnf_which_implies_wit_16 :=
forall (prop: smt_prop) (op: SmtPropBop) (lt: smt_prop) (rt: smt_prop) (rt': smt_prop) (lt': smt_prop) (op': SmtPropBop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)),
  TT && emp 
|--
  “ (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_17 :=
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = (SmtPTID (prop)))) (PreH2 : (p_type = 6)),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  (store_SmtProp' p prop )
|--
  EX (op: SmtPropUop)  (sub_prop: smt_prop)  (y: Z) ,
  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
) \/
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = (SmtPTID (prop)))) (PreH2 : (p_type = 6)),
  (store_SmtProp' p prop )
|--
  EX (op: SmtPropUop)  (sub_prop: smt_prop)  (y: Z) ,
  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (prop = (SmtU (op) (sub_prop))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "op")) # Int  |-> (SmtPUID (op)))
  **  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Unary_prop" .ₛ "prop1")) # Ptr  |-> y)
  **  (store_SmtProp y sub_prop )
).

Definition prop2cnf_which_implies_wit_18 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_18_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((prop_cnt_inf_SmtProp (prop)) <= pcnt)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  ((prop_cnt_inf_SmtProp (sub_prop)) <= pcnt)
.

Definition prop2cnf_which_implies_wit_19 :=
(
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ ((SmtProp_size (sub_prop)) <= 10000) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_19_split_goal_1 :=
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  ((SmtProp_size (sub_prop)) <= 10000)
.

Definition prop2cnf_which_implies_wit_20 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_20_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (sub_prop)) ) ))
.

Definition prop2cnf_which_implies_wit_21 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ (pcnt <= (40000 - (SmtProp_size (sub_prop)) )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  TT && emp 
|--
  “ (pcnt <= (40000 - (SmtProp_size (sub_prop)) )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_21_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop)  (PreH1 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH2 : (prop = (SmtU (op) (sub_prop)))),
  (pcnt <= (40000 - (SmtProp_size (sub_prop)) ))
.

Definition prop2cnf_which_implies_wit_22 :=
(
forall (prop: smt_prop) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) ,
  (store_predata data clist' pcnt' ccnt' )
|--
  EX (y'': Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
) \/
(
forall (prop: smt_prop) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) ,
  (store_predata data clist' pcnt' ccnt' )
|--
  EX (y'': Z) ,
  “ (data <> 0) ”
  &&  “ (((@Zlength (@list Z)) (clist')) = ccnt') ”
  &&  “ ((prop_cnt_inf (clist')) <= pcnt') ”
  &&  “ (pcnt' >= 0) ”
  &&  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> pcnt')
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
).

Definition prop2cnf_which_implies_wit_23 :=
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtU (op') (sub_prop')))),
  TT && emp 
|--
  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  “ (pcnt' <= 39999) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtU (op') (sub_prop')))),
  TT && emp 
|--
  “ (pcnt' <= 39999) ”
  &&  “ (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_23_split_goal_1 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtU (op') (sub_prop')))),
  (pcnt' <= 39999)
.

Definition prop2cnf_which_implies_wit_23_split_goal_2 :=
forall (prop: smt_prop) (pcnt: Z) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (pcnt' <= (pcnt + (SmtProp_size (sub_prop')) ))) (PreH2 : (pcnt <= (40000 - (SmtProp_size (prop)) ))) (PreH3 : (prop = (SmtU (op') (sub_prop')))),
  (pcnt' <= ((pcnt + (SmtProp_size (prop)) ) - 1 ))
.

Definition prop2cnf_which_implies_wit_24 :=
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (sub_prop': smt_prop) (op': SmtPropUop) (res: Z)  (PreH1 : (pcnt' >= 0)) (PreH2 : (res = (pcnt' + 1 ))),
  TT && emp 
|--
  “ (res <> 0) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_25 :=
(
forall (prop: smt_prop) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (y'': Z)  (PreH1 : (data <> 0)) (PreH2 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH3 : ((prop_cnt_inf (clist')) <= pcnt')),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
|--
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
) \/
(
forall (prop: smt_prop) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (y'': Z)  (PreH1 : (ccnt' <= INT_MAX)) (PreH2 : ((pcnt' + 1 ) <= INT_MAX)) (PreH3 : (ccnt' >= INT_MIN)) (PreH4 : ((pcnt' + 1 ) >= INT_MIN)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH7 : ((prop_cnt_inf (clist')) <= pcnt')),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
|--
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
).

Definition prop2cnf_which_implies_wit_25_split_goal_spatial :=
forall (prop: smt_prop) (data: Z) (op: SmtPropUop) (sub_prop: smt_prop) (ccnt': Z) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop) (y'': Z)  (PreH1 : (ccnt' <= INT_MAX)) (PreH2 : ((pcnt' + 1 ) <= INT_MAX)) (PreH3 : (ccnt' >= INT_MIN)) (PreH4 : ((pcnt' + 1 ) >= INT_MIN)) (PreH5 : (data <> 0)) (PreH6 : (((@Zlength (@list Z)) (clist')) = ccnt')) (PreH7 : ((prop_cnt_inf (clist')) <= pcnt')),
  ((&((data)  # "PreData" ->ₛ "cnf_res")) # Ptr  |-> y'')
  **  ((&((data)  # "PreData" ->ₛ "prop_cnt")) # Int  |-> (pcnt' + 1 ))
  **  ((&((data)  # "PreData" ->ₛ "clause_cnt")) # Int  |-> ccnt')
  **  (sll_cnf_list y'' clist' )
|--
  (store_predata data clist' (pcnt' + 1 ) ccnt' )
.

Definition prop2cnf_which_implies_wit_26 :=
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop) (pcnt': Z) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : ((prop_cnt_inf (clist')) <= pcnt')),
  TT && emp 
|--
  “ (((prop_cnt_inf (clist')) + 1 ) <= (pcnt' + 1 )) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_27 :=
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH2 : (prop = (SmtU (op') (sub_prop')))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  emp
) \/
(
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH2 : (prop = (SmtU (op') (sub_prop')))),
  TT && emp 
|--
  “ (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 )) ”
  &&  emp
).

Definition prop2cnf_which_implies_wit_27_split_goal_1 :=
forall (prop: smt_prop) (clist: (@list (@list Z))) (op: SmtPropUop) (sub_prop: smt_prop) (clist': (@list (@list Z))) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (sub_prop')) ) ))) (PreH2 : (prop = (SmtU (op') (sub_prop')))),
  (((@Zlength (@list Z)) (clist')) <= ((((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) ) - 4 ))
.

Definition prop2cnf_which_implies_wit_28 :=
forall (prop: smt_prop) (op: SmtPropUop) (sub_prop: smt_prop) (sub_prop': smt_prop) (op': SmtPropUop)  (PreH1 : ((SmtProp_size (prop)) <= 10000)),
  TT && emp 
|--
  “ (((4 * (SmtProp_size (prop)) ) - 4 ) <= 39996) ”
  &&  emp
.

Definition prop2cnf_which_implies_wit_29 :=
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = 7)) (PreH2 : (p_type = (SmtPTID (prop)))),
  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> p_type)
  **  (store_SmtProp' p prop )
|--
  EX (var: Z) ,
  “ (prop = (SmtV (var))) ”
  &&  “ (var <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Propvar")) # Int  |-> var)
  **  ((&((p)  # "SmtProp" ->ₛ "type")) # Int  |-> (SmtPTID (prop)))
) \/
(
forall (prop: smt_prop) (p: Z) (p_type: Z)  (PreH1 : (p_type = 7)) (PreH2 : (p_type = (SmtPTID (prop)))),
  (store_SmtProp' p prop )
|--
  EX (var: Z) ,
  “ (p_type = (SmtPTID (prop))) ”
  &&  “ (prop = (SmtV (var))) ”
  &&  “ (var <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "SmtProp" ->ₛ "prop" .ₛ "Propvar")) # Int  |-> var)
).

Module Type VC_Correct.


Axiom proof_of_clause_gen_unary_safety_wit_1 : clause_gen_unary_safety_wit_1.
Axiom proof_of_clause_gen_unary_safety_wit_2 : clause_gen_unary_safety_wit_2.
Axiom proof_of_clause_gen_unary_safety_wit_3 : clause_gen_unary_safety_wit_3.
Axiom proof_of_clause_gen_unary_safety_wit_4 : clause_gen_unary_safety_wit_4.
Axiom proof_of_clause_gen_unary_safety_wit_5 : clause_gen_unary_safety_wit_5.
Axiom proof_of_clause_gen_unary_safety_wit_6 : clause_gen_unary_safety_wit_6.
Axiom proof_of_clause_gen_unary_safety_wit_7 : clause_gen_unary_safety_wit_7.
Axiom proof_of_clause_gen_unary_safety_wit_8 : clause_gen_unary_safety_wit_8.
Axiom proof_of_clause_gen_unary_safety_wit_9 : clause_gen_unary_safety_wit_9.
Axiom proof_of_clause_gen_unary_return_wit_1 : clause_gen_unary_return_wit_1.
Axiom proof_of_clause_gen_unary_partial_solve_wit_1 : clause_gen_unary_partial_solve_wit_1.
Axiom proof_of_clause_gen_unary_partial_solve_wit_2 : clause_gen_unary_partial_solve_wit_2.
Axiom proof_of_clause_gen_unary_partial_solve_wit_3 : clause_gen_unary_partial_solve_wit_3.
Axiom proof_of_clause_gen_unary_partial_solve_wit_4 : clause_gen_unary_partial_solve_wit_4.
Axiom proof_of_clause_gen_unary_partial_solve_wit_5 : clause_gen_unary_partial_solve_wit_5.
Axiom proof_of_clause_gen_unary_partial_solve_wit_6 : clause_gen_unary_partial_solve_wit_6.
Axiom proof_of_clause_gen_unary_partial_solve_wit_7 : clause_gen_unary_partial_solve_wit_7.
Axiom proof_of_clause_gen_unary_partial_solve_wit_8 : clause_gen_unary_partial_solve_wit_8.
Axiom proof_of_clause_gen_unary_partial_solve_wit_9 : clause_gen_unary_partial_solve_wit_9.
Axiom proof_of_clause_gen_unary_which_implies_wit_1 : clause_gen_unary_which_implies_wit_1.
Axiom proof_of_clause_gen_binary_safety_wit_1 : clause_gen_binary_safety_wit_1.
Axiom proof_of_clause_gen_binary_safety_wit_2 : clause_gen_binary_safety_wit_2.
Axiom proof_of_clause_gen_binary_safety_wit_3 : clause_gen_binary_safety_wit_3.
Axiom proof_of_clause_gen_binary_safety_wit_4 : clause_gen_binary_safety_wit_4.
Axiom proof_of_clause_gen_binary_safety_wit_5 : clause_gen_binary_safety_wit_5.
Axiom proof_of_clause_gen_binary_safety_wit_6 : clause_gen_binary_safety_wit_6.
Axiom proof_of_clause_gen_binary_safety_wit_7 : clause_gen_binary_safety_wit_7.
Axiom proof_of_clause_gen_binary_safety_wit_8 : clause_gen_binary_safety_wit_8.
Axiom proof_of_clause_gen_binary_safety_wit_9 : clause_gen_binary_safety_wit_9.
Axiom proof_of_clause_gen_binary_safety_wit_10 : clause_gen_binary_safety_wit_10.
Axiom proof_of_clause_gen_binary_safety_wit_11 : clause_gen_binary_safety_wit_11.
Axiom proof_of_clause_gen_binary_safety_wit_12 : clause_gen_binary_safety_wit_12.
Axiom proof_of_clause_gen_binary_safety_wit_13 : clause_gen_binary_safety_wit_13.
Axiom proof_of_clause_gen_binary_safety_wit_14 : clause_gen_binary_safety_wit_14.
Axiom proof_of_clause_gen_binary_safety_wit_15 : clause_gen_binary_safety_wit_15.
Axiom proof_of_clause_gen_binary_safety_wit_16 : clause_gen_binary_safety_wit_16.
Axiom proof_of_clause_gen_binary_safety_wit_17 : clause_gen_binary_safety_wit_17.
Axiom proof_of_clause_gen_binary_safety_wit_18 : clause_gen_binary_safety_wit_18.
Axiom proof_of_clause_gen_binary_safety_wit_19 : clause_gen_binary_safety_wit_19.
Axiom proof_of_clause_gen_binary_safety_wit_20 : clause_gen_binary_safety_wit_20.
Axiom proof_of_clause_gen_binary_safety_wit_21 : clause_gen_binary_safety_wit_21.
Axiom proof_of_clause_gen_binary_safety_wit_22 : clause_gen_binary_safety_wit_22.
Axiom proof_of_clause_gen_binary_safety_wit_23 : clause_gen_binary_safety_wit_23.
Axiom proof_of_clause_gen_binary_safety_wit_24 : clause_gen_binary_safety_wit_24.
Axiom proof_of_clause_gen_binary_safety_wit_25 : clause_gen_binary_safety_wit_25.
Axiom proof_of_clause_gen_binary_safety_wit_26 : clause_gen_binary_safety_wit_26.
Axiom proof_of_clause_gen_binary_safety_wit_27 : clause_gen_binary_safety_wit_27.
Axiom proof_of_clause_gen_binary_safety_wit_28 : clause_gen_binary_safety_wit_28.
Axiom proof_of_clause_gen_binary_safety_wit_29 : clause_gen_binary_safety_wit_29.
Axiom proof_of_clause_gen_binary_safety_wit_30 : clause_gen_binary_safety_wit_30.
Axiom proof_of_clause_gen_binary_safety_wit_31 : clause_gen_binary_safety_wit_31.
Axiom proof_of_clause_gen_binary_safety_wit_32 : clause_gen_binary_safety_wit_32.
Axiom proof_of_clause_gen_binary_safety_wit_33 : clause_gen_binary_safety_wit_33.
Axiom proof_of_clause_gen_binary_safety_wit_34 : clause_gen_binary_safety_wit_34.
Axiom proof_of_clause_gen_binary_safety_wit_35 : clause_gen_binary_safety_wit_35.
Axiom proof_of_clause_gen_binary_safety_wit_36 : clause_gen_binary_safety_wit_36.
Axiom proof_of_clause_gen_binary_safety_wit_37 : clause_gen_binary_safety_wit_37.
Axiom proof_of_clause_gen_binary_safety_wit_38 : clause_gen_binary_safety_wit_38.
Axiom proof_of_clause_gen_binary_safety_wit_39 : clause_gen_binary_safety_wit_39.
Axiom proof_of_clause_gen_binary_safety_wit_40 : clause_gen_binary_safety_wit_40.
Axiom proof_of_clause_gen_binary_safety_wit_41 : clause_gen_binary_safety_wit_41.
Axiom proof_of_clause_gen_binary_safety_wit_42 : clause_gen_binary_safety_wit_42.
Axiom proof_of_clause_gen_binary_safety_wit_43 : clause_gen_binary_safety_wit_43.
Axiom proof_of_clause_gen_binary_safety_wit_44 : clause_gen_binary_safety_wit_44.
Axiom proof_of_clause_gen_binary_safety_wit_45 : clause_gen_binary_safety_wit_45.
Axiom proof_of_clause_gen_binary_safety_wit_46 : clause_gen_binary_safety_wit_46.
Axiom proof_of_clause_gen_binary_safety_wit_47 : clause_gen_binary_safety_wit_47.
Axiom proof_of_clause_gen_binary_safety_wit_48 : clause_gen_binary_safety_wit_48.
Axiom proof_of_clause_gen_binary_safety_wit_49 : clause_gen_binary_safety_wit_49.
Axiom proof_of_clause_gen_binary_safety_wit_50 : clause_gen_binary_safety_wit_50.
Axiom proof_of_clause_gen_binary_safety_wit_51 : clause_gen_binary_safety_wit_51.
Axiom proof_of_clause_gen_binary_safety_wit_52 : clause_gen_binary_safety_wit_52.
Axiom proof_of_clause_gen_binary_safety_wit_53 : clause_gen_binary_safety_wit_53.
Axiom proof_of_clause_gen_binary_safety_wit_54 : clause_gen_binary_safety_wit_54.
Axiom proof_of_clause_gen_binary_safety_wit_55 : clause_gen_binary_safety_wit_55.
Axiom proof_of_clause_gen_binary_safety_wit_56 : clause_gen_binary_safety_wit_56.
Axiom proof_of_clause_gen_binary_safety_wit_57 : clause_gen_binary_safety_wit_57.
Axiom proof_of_clause_gen_binary_safety_wit_58 : clause_gen_binary_safety_wit_58.
Axiom proof_of_clause_gen_binary_safety_wit_59 : clause_gen_binary_safety_wit_59.
Axiom proof_of_clause_gen_binary_safety_wit_60 : clause_gen_binary_safety_wit_60.
Axiom proof_of_clause_gen_binary_safety_wit_61 : clause_gen_binary_safety_wit_61.
Axiom proof_of_clause_gen_binary_safety_wit_62 : clause_gen_binary_safety_wit_62.
Axiom proof_of_clause_gen_binary_safety_wit_63 : clause_gen_binary_safety_wit_63.
Axiom proof_of_clause_gen_binary_safety_wit_64 : clause_gen_binary_safety_wit_64.
Axiom proof_of_clause_gen_binary_safety_wit_65 : clause_gen_binary_safety_wit_65.
Axiom proof_of_clause_gen_binary_safety_wit_66 : clause_gen_binary_safety_wit_66.
Axiom proof_of_clause_gen_binary_safety_wit_67 : clause_gen_binary_safety_wit_67.
Axiom proof_of_clause_gen_binary_safety_wit_68 : clause_gen_binary_safety_wit_68.
Axiom proof_of_clause_gen_binary_safety_wit_69 : clause_gen_binary_safety_wit_69.
Axiom proof_of_clause_gen_binary_safety_wit_70 : clause_gen_binary_safety_wit_70.
Axiom proof_of_clause_gen_binary_safety_wit_71 : clause_gen_binary_safety_wit_71.
Axiom proof_of_clause_gen_binary_safety_wit_72 : clause_gen_binary_safety_wit_72.
Axiom proof_of_clause_gen_binary_safety_wit_73 : clause_gen_binary_safety_wit_73.
Axiom proof_of_clause_gen_binary_safety_wit_74 : clause_gen_binary_safety_wit_74.
Axiom proof_of_clause_gen_binary_safety_wit_75 : clause_gen_binary_safety_wit_75.
Axiom proof_of_clause_gen_binary_safety_wit_76 : clause_gen_binary_safety_wit_76.
Axiom proof_of_clause_gen_binary_safety_wit_77 : clause_gen_binary_safety_wit_77.
Axiom proof_of_clause_gen_binary_safety_wit_78 : clause_gen_binary_safety_wit_78.
Axiom proof_of_clause_gen_binary_safety_wit_79 : clause_gen_binary_safety_wit_79.
Axiom proof_of_clause_gen_binary_safety_wit_80 : clause_gen_binary_safety_wit_80.
Axiom proof_of_clause_gen_binary_safety_wit_81 : clause_gen_binary_safety_wit_81.
Axiom proof_of_clause_gen_binary_safety_wit_82 : clause_gen_binary_safety_wit_82.
Axiom proof_of_clause_gen_binary_safety_wit_83 : clause_gen_binary_safety_wit_83.
Axiom proof_of_clause_gen_binary_safety_wit_84 : clause_gen_binary_safety_wit_84.
Axiom proof_of_clause_gen_binary_safety_wit_85 : clause_gen_binary_safety_wit_85.
Axiom proof_of_clause_gen_binary_safety_wit_86 : clause_gen_binary_safety_wit_86.
Axiom proof_of_clause_gen_binary_safety_wit_87 : clause_gen_binary_safety_wit_87.
Axiom proof_of_clause_gen_binary_safety_wit_88 : clause_gen_binary_safety_wit_88.
Axiom proof_of_clause_gen_binary_safety_wit_89 : clause_gen_binary_safety_wit_89.
Axiom proof_of_clause_gen_binary_safety_wit_90 : clause_gen_binary_safety_wit_90.
Axiom proof_of_clause_gen_binary_safety_wit_91 : clause_gen_binary_safety_wit_91.
Axiom proof_of_clause_gen_binary_safety_wit_92 : clause_gen_binary_safety_wit_92.
Axiom proof_of_clause_gen_binary_safety_wit_93 : clause_gen_binary_safety_wit_93.
Axiom proof_of_clause_gen_binary_safety_wit_94 : clause_gen_binary_safety_wit_94.
Axiom proof_of_clause_gen_binary_safety_wit_95 : clause_gen_binary_safety_wit_95.
Axiom proof_of_clause_gen_binary_safety_wit_96 : clause_gen_binary_safety_wit_96.
Axiom proof_of_clause_gen_binary_safety_wit_97 : clause_gen_binary_safety_wit_97.
Axiom proof_of_clause_gen_binary_safety_wit_98 : clause_gen_binary_safety_wit_98.
Axiom proof_of_clause_gen_binary_safety_wit_99 : clause_gen_binary_safety_wit_99.
Axiom proof_of_clause_gen_binary_safety_wit_100 : clause_gen_binary_safety_wit_100.
Axiom proof_of_clause_gen_binary_safety_wit_101 : clause_gen_binary_safety_wit_101.
Axiom proof_of_clause_gen_binary_safety_wit_102 : clause_gen_binary_safety_wit_102.
Axiom proof_of_clause_gen_binary_safety_wit_103 : clause_gen_binary_safety_wit_103.
Axiom proof_of_clause_gen_binary_safety_wit_104 : clause_gen_binary_safety_wit_104.
Axiom proof_of_clause_gen_binary_safety_wit_105 : clause_gen_binary_safety_wit_105.
Axiom proof_of_clause_gen_binary_safety_wit_106 : clause_gen_binary_safety_wit_106.
Axiom proof_of_clause_gen_binary_safety_wit_107 : clause_gen_binary_safety_wit_107.
Axiom proof_of_clause_gen_binary_safety_wit_108 : clause_gen_binary_safety_wit_108.
Axiom proof_of_clause_gen_binary_safety_wit_109 : clause_gen_binary_safety_wit_109.
Axiom proof_of_clause_gen_binary_safety_wit_110 : clause_gen_binary_safety_wit_110.
Axiom proof_of_clause_gen_binary_safety_wit_111 : clause_gen_binary_safety_wit_111.
Axiom proof_of_clause_gen_binary_safety_wit_112 : clause_gen_binary_safety_wit_112.
Axiom proof_of_clause_gen_binary_safety_wit_113 : clause_gen_binary_safety_wit_113.
Axiom proof_of_clause_gen_binary_safety_wit_114 : clause_gen_binary_safety_wit_114.
Axiom proof_of_clause_gen_binary_safety_wit_115 : clause_gen_binary_safety_wit_115.
Axiom proof_of_clause_gen_binary_safety_wit_116 : clause_gen_binary_safety_wit_116.
Axiom proof_of_clause_gen_binary_safety_wit_117 : clause_gen_binary_safety_wit_117.
Axiom proof_of_clause_gen_binary_safety_wit_118 : clause_gen_binary_safety_wit_118.
Axiom proof_of_clause_gen_binary_safety_wit_119 : clause_gen_binary_safety_wit_119.
Axiom proof_of_clause_gen_binary_safety_wit_120 : clause_gen_binary_safety_wit_120.
Axiom proof_of_clause_gen_binary_safety_wit_121 : clause_gen_binary_safety_wit_121.
Axiom proof_of_clause_gen_binary_safety_wit_122 : clause_gen_binary_safety_wit_122.
Axiom proof_of_clause_gen_binary_safety_wit_123 : clause_gen_binary_safety_wit_123.
Axiom proof_of_clause_gen_binary_safety_wit_124 : clause_gen_binary_safety_wit_124.
Axiom proof_of_clause_gen_binary_safety_wit_125 : clause_gen_binary_safety_wit_125.
Axiom proof_of_clause_gen_binary_safety_wit_126 : clause_gen_binary_safety_wit_126.
Axiom proof_of_clause_gen_binary_safety_wit_127 : clause_gen_binary_safety_wit_127.
Axiom proof_of_clause_gen_binary_safety_wit_128 : clause_gen_binary_safety_wit_128.
Axiom proof_of_clause_gen_binary_safety_wit_129 : clause_gen_binary_safety_wit_129.
Axiom proof_of_clause_gen_binary_safety_wit_130 : clause_gen_binary_safety_wit_130.
Axiom proof_of_clause_gen_binary_safety_wit_131 : clause_gen_binary_safety_wit_131.
Axiom proof_of_clause_gen_binary_safety_wit_132 : clause_gen_binary_safety_wit_132.
Axiom proof_of_clause_gen_binary_safety_wit_133 : clause_gen_binary_safety_wit_133.
Axiom proof_of_clause_gen_binary_safety_wit_134 : clause_gen_binary_safety_wit_134.
Axiom proof_of_clause_gen_binary_safety_wit_135 : clause_gen_binary_safety_wit_135.
Axiom proof_of_clause_gen_binary_safety_wit_136 : clause_gen_binary_safety_wit_136.
Axiom proof_of_clause_gen_binary_return_wit_1 : clause_gen_binary_return_wit_1.
Axiom proof_of_clause_gen_binary_return_wit_2 : clause_gen_binary_return_wit_2.
Axiom proof_of_clause_gen_binary_return_wit_3 : clause_gen_binary_return_wit_3.
Axiom proof_of_clause_gen_binary_return_wit_4 : clause_gen_binary_return_wit_4.
Axiom proof_of_clause_gen_binary_return_wit_5 : clause_gen_binary_return_wit_5.
Axiom proof_of_clause_gen_binary_return_wit_6 : clause_gen_binary_return_wit_6.
Axiom proof_of_clause_gen_binary_return_wit_7 : clause_gen_binary_return_wit_7.
Axiom proof_of_clause_gen_binary_return_wit_8 : clause_gen_binary_return_wit_8.
Axiom proof_of_clause_gen_binary_partial_solve_wit_1 : clause_gen_binary_partial_solve_wit_1.
Axiom proof_of_clause_gen_binary_partial_solve_wit_2 : clause_gen_binary_partial_solve_wit_2.
Axiom proof_of_clause_gen_binary_partial_solve_wit_3 : clause_gen_binary_partial_solve_wit_3.
Axiom proof_of_clause_gen_binary_partial_solve_wit_4 : clause_gen_binary_partial_solve_wit_4.
Axiom proof_of_clause_gen_binary_partial_solve_wit_5 : clause_gen_binary_partial_solve_wit_5.
Axiom proof_of_clause_gen_binary_partial_solve_wit_6 : clause_gen_binary_partial_solve_wit_6.
Axiom proof_of_clause_gen_binary_partial_solve_wit_7 : clause_gen_binary_partial_solve_wit_7.
Axiom proof_of_clause_gen_binary_partial_solve_wit_8 : clause_gen_binary_partial_solve_wit_8.
Axiom proof_of_clause_gen_binary_partial_solve_wit_9 : clause_gen_binary_partial_solve_wit_9.
Axiom proof_of_clause_gen_binary_partial_solve_wit_10 : clause_gen_binary_partial_solve_wit_10.
Axiom proof_of_clause_gen_binary_partial_solve_wit_11 : clause_gen_binary_partial_solve_wit_11.
Axiom proof_of_clause_gen_binary_partial_solve_wit_12 : clause_gen_binary_partial_solve_wit_12.
Axiom proof_of_clause_gen_binary_partial_solve_wit_13 : clause_gen_binary_partial_solve_wit_13.
Axiom proof_of_clause_gen_binary_partial_solve_wit_14 : clause_gen_binary_partial_solve_wit_14.
Axiom proof_of_clause_gen_binary_partial_solve_wit_15 : clause_gen_binary_partial_solve_wit_15.
Axiom proof_of_clause_gen_binary_partial_solve_wit_16 : clause_gen_binary_partial_solve_wit_16.
Axiom proof_of_clause_gen_binary_partial_solve_wit_17 : clause_gen_binary_partial_solve_wit_17.
Axiom proof_of_clause_gen_binary_partial_solve_wit_18 : clause_gen_binary_partial_solve_wit_18.
Axiom proof_of_clause_gen_binary_partial_solve_wit_19 : clause_gen_binary_partial_solve_wit_19.
Axiom proof_of_clause_gen_binary_partial_solve_wit_20 : clause_gen_binary_partial_solve_wit_20.
Axiom proof_of_clause_gen_binary_partial_solve_wit_21 : clause_gen_binary_partial_solve_wit_21.
Axiom proof_of_clause_gen_binary_partial_solve_wit_22 : clause_gen_binary_partial_solve_wit_22.
Axiom proof_of_clause_gen_binary_partial_solve_wit_23 : clause_gen_binary_partial_solve_wit_23.
Axiom proof_of_clause_gen_binary_partial_solve_wit_24 : clause_gen_binary_partial_solve_wit_24.
Axiom proof_of_clause_gen_binary_partial_solve_wit_25 : clause_gen_binary_partial_solve_wit_25.
Axiom proof_of_clause_gen_binary_partial_solve_wit_26 : clause_gen_binary_partial_solve_wit_26.
Axiom proof_of_clause_gen_binary_partial_solve_wit_27 : clause_gen_binary_partial_solve_wit_27.
Axiom proof_of_clause_gen_binary_partial_solve_wit_28 : clause_gen_binary_partial_solve_wit_28.
Axiom proof_of_clause_gen_binary_partial_solve_wit_29 : clause_gen_binary_partial_solve_wit_29.
Axiom proof_of_clause_gen_binary_partial_solve_wit_30 : clause_gen_binary_partial_solve_wit_30.
Axiom proof_of_clause_gen_binary_partial_solve_wit_31 : clause_gen_binary_partial_solve_wit_31.
Axiom proof_of_clause_gen_binary_partial_solve_wit_32 : clause_gen_binary_partial_solve_wit_32.
Axiom proof_of_clause_gen_binary_partial_solve_wit_33 : clause_gen_binary_partial_solve_wit_33.
Axiom proof_of_clause_gen_binary_partial_solve_wit_34 : clause_gen_binary_partial_solve_wit_34.
Axiom proof_of_clause_gen_binary_partial_solve_wit_35 : clause_gen_binary_partial_solve_wit_35.
Axiom proof_of_clause_gen_binary_partial_solve_wit_36 : clause_gen_binary_partial_solve_wit_36.
Axiom proof_of_clause_gen_binary_partial_solve_wit_37 : clause_gen_binary_partial_solve_wit_37.
Axiom proof_of_clause_gen_binary_partial_solve_wit_38 : clause_gen_binary_partial_solve_wit_38.
Axiom proof_of_clause_gen_binary_partial_solve_wit_39 : clause_gen_binary_partial_solve_wit_39.
Axiom proof_of_clause_gen_binary_partial_solve_wit_40 : clause_gen_binary_partial_solve_wit_40.
Axiom proof_of_clause_gen_binary_partial_solve_wit_41 : clause_gen_binary_partial_solve_wit_41.
Axiom proof_of_clause_gen_binary_partial_solve_wit_42 : clause_gen_binary_partial_solve_wit_42.
Axiom proof_of_clause_gen_binary_partial_solve_wit_43 : clause_gen_binary_partial_solve_wit_43.
Axiom proof_of_clause_gen_binary_partial_solve_wit_44 : clause_gen_binary_partial_solve_wit_44.
Axiom proof_of_clause_gen_binary_partial_solve_wit_45 : clause_gen_binary_partial_solve_wit_45.
Axiom proof_of_clause_gen_binary_partial_solve_wit_46 : clause_gen_binary_partial_solve_wit_46.
Axiom proof_of_clause_gen_binary_partial_solve_wit_47 : clause_gen_binary_partial_solve_wit_47.
Axiom proof_of_clause_gen_binary_partial_solve_wit_48 : clause_gen_binary_partial_solve_wit_48.
Axiom proof_of_clause_gen_binary_partial_solve_wit_49 : clause_gen_binary_partial_solve_wit_49.
Axiom proof_of_clause_gen_binary_partial_solve_wit_50 : clause_gen_binary_partial_solve_wit_50.
Axiom proof_of_clause_gen_binary_partial_solve_wit_51 : clause_gen_binary_partial_solve_wit_51.
Axiom proof_of_clause_gen_binary_partial_solve_wit_52 : clause_gen_binary_partial_solve_wit_52.
Axiom proof_of_clause_gen_binary_partial_solve_wit_53 : clause_gen_binary_partial_solve_wit_53.
Axiom proof_of_clause_gen_binary_partial_solve_wit_54 : clause_gen_binary_partial_solve_wit_54.
Axiom proof_of_clause_gen_binary_partial_solve_wit_55 : clause_gen_binary_partial_solve_wit_55.
Axiom proof_of_clause_gen_binary_partial_solve_wit_56 : clause_gen_binary_partial_solve_wit_56.
Axiom proof_of_clause_gen_binary_partial_solve_wit_57 : clause_gen_binary_partial_solve_wit_57.
Axiom proof_of_clause_gen_binary_partial_solve_wit_58 : clause_gen_binary_partial_solve_wit_58.
Axiom proof_of_clause_gen_binary_partial_solve_wit_59 : clause_gen_binary_partial_solve_wit_59.
Axiom proof_of_clause_gen_binary_partial_solve_wit_60 : clause_gen_binary_partial_solve_wit_60.
Axiom proof_of_clause_gen_binary_partial_solve_wit_61 : clause_gen_binary_partial_solve_wit_61.
Axiom proof_of_clause_gen_binary_partial_solve_wit_62 : clause_gen_binary_partial_solve_wit_62.
Axiom proof_of_clause_gen_binary_partial_solve_wit_63 : clause_gen_binary_partial_solve_wit_63.
Axiom proof_of_clause_gen_binary_partial_solve_wit_64 : clause_gen_binary_partial_solve_wit_64.
Axiom proof_of_clause_gen_binary_partial_solve_wit_65 : clause_gen_binary_partial_solve_wit_65.
Axiom proof_of_clause_gen_binary_partial_solve_wit_66 : clause_gen_binary_partial_solve_wit_66.
Axiom proof_of_clause_gen_binary_partial_solve_wit_67 : clause_gen_binary_partial_solve_wit_67.
Axiom proof_of_clause_gen_binary_partial_solve_wit_68 : clause_gen_binary_partial_solve_wit_68.
Axiom proof_of_clause_gen_binary_partial_solve_wit_69 : clause_gen_binary_partial_solve_wit_69.
Axiom proof_of_clause_gen_binary_partial_solve_wit_70 : clause_gen_binary_partial_solve_wit_70.
Axiom proof_of_clause_gen_binary_partial_solve_wit_71 : clause_gen_binary_partial_solve_wit_71.
Axiom proof_of_clause_gen_binary_partial_solve_wit_72 : clause_gen_binary_partial_solve_wit_72.
Axiom proof_of_clause_gen_binary_partial_solve_wit_73 : clause_gen_binary_partial_solve_wit_73.
Axiom proof_of_clause_gen_binary_partial_solve_wit_74 : clause_gen_binary_partial_solve_wit_74.
Axiom proof_of_clause_gen_binary_partial_solve_wit_75 : clause_gen_binary_partial_solve_wit_75.
Axiom proof_of_clause_gen_binary_partial_solve_wit_76 : clause_gen_binary_partial_solve_wit_76.
Axiom proof_of_clause_gen_binary_partial_solve_wit_77 : clause_gen_binary_partial_solve_wit_77.
Axiom proof_of_clause_gen_binary_partial_solve_wit_78 : clause_gen_binary_partial_solve_wit_78.
Axiom proof_of_clause_gen_binary_partial_solve_wit_79 : clause_gen_binary_partial_solve_wit_79.
Axiom proof_of_clause_gen_binary_partial_solve_wit_80 : clause_gen_binary_partial_solve_wit_80.
Axiom proof_of_clause_gen_binary_partial_solve_wit_81 : clause_gen_binary_partial_solve_wit_81.
Axiom proof_of_clause_gen_binary_partial_solve_wit_82 : clause_gen_binary_partial_solve_wit_82.
Axiom proof_of_clause_gen_binary_partial_solve_wit_83 : clause_gen_binary_partial_solve_wit_83.
Axiom proof_of_clause_gen_binary_partial_solve_wit_84 : clause_gen_binary_partial_solve_wit_84.
Axiom proof_of_clause_gen_binary_partial_solve_wit_85 : clause_gen_binary_partial_solve_wit_85.
Axiom proof_of_clause_gen_binary_partial_solve_wit_86 : clause_gen_binary_partial_solve_wit_86.
Axiom proof_of_clause_gen_binary_partial_solve_wit_87 : clause_gen_binary_partial_solve_wit_87.
Axiom proof_of_clause_gen_binary_partial_solve_wit_88 : clause_gen_binary_partial_solve_wit_88.
Axiom proof_of_clause_gen_binary_partial_solve_wit_89 : clause_gen_binary_partial_solve_wit_89.
Axiom proof_of_clause_gen_binary_partial_solve_wit_90 : clause_gen_binary_partial_solve_wit_90.
Axiom proof_of_clause_gen_binary_partial_solve_wit_91 : clause_gen_binary_partial_solve_wit_91.
Axiom proof_of_clause_gen_binary_partial_solve_wit_92 : clause_gen_binary_partial_solve_wit_92.
Axiom proof_of_clause_gen_binary_partial_solve_wit_93 : clause_gen_binary_partial_solve_wit_93.
Axiom proof_of_clause_gen_binary_partial_solve_wit_94 : clause_gen_binary_partial_solve_wit_94.
Axiom proof_of_clause_gen_binary_partial_solve_wit_95 : clause_gen_binary_partial_solve_wit_95.
Axiom proof_of_clause_gen_binary_partial_solve_wit_96 : clause_gen_binary_partial_solve_wit_96.
Axiom proof_of_clause_gen_binary_partial_solve_wit_97 : clause_gen_binary_partial_solve_wit_97.
Axiom proof_of_clause_gen_binary_partial_solve_wit_98 : clause_gen_binary_partial_solve_wit_98.
Axiom proof_of_clause_gen_binary_partial_solve_wit_99 : clause_gen_binary_partial_solve_wit_99.
Axiom proof_of_clause_gen_binary_partial_solve_wit_100 : clause_gen_binary_partial_solve_wit_100.
Axiom proof_of_clause_gen_binary_partial_solve_wit_101 : clause_gen_binary_partial_solve_wit_101.
Axiom proof_of_clause_gen_binary_partial_solve_wit_102 : clause_gen_binary_partial_solve_wit_102.
Axiom proof_of_clause_gen_binary_partial_solve_wit_103 : clause_gen_binary_partial_solve_wit_103.
Axiom proof_of_clause_gen_binary_partial_solve_wit_104 : clause_gen_binary_partial_solve_wit_104.
Axiom proof_of_clause_gen_binary_partial_solve_wit_105 : clause_gen_binary_partial_solve_wit_105.
Axiom proof_of_clause_gen_binary_which_implies_wit_1 : clause_gen_binary_which_implies_wit_1.
Axiom proof_of_prop2cnf_safety_wit_1 : prop2cnf_safety_wit_1.
Axiom proof_of_prop2cnf_safety_wit_2 : prop2cnf_safety_wit_2.
Axiom proof_of_prop2cnf_safety_wit_3 : prop2cnf_safety_wit_3.
Axiom proof_of_prop2cnf_safety_wit_4 : prop2cnf_safety_wit_4.
Axiom proof_of_prop2cnf_safety_wit_5 : prop2cnf_safety_wit_5.
Axiom proof_of_prop2cnf_safety_wit_6 : prop2cnf_safety_wit_6.
Axiom proof_of_prop2cnf_safety_wit_7 : prop2cnf_safety_wit_7.
Axiom proof_of_prop2cnf_safety_wit_8 : prop2cnf_safety_wit_8.
Axiom proof_of_prop2cnf_safety_wit_9 : prop2cnf_safety_wit_9.
Axiom proof_of_prop2cnf_entail_wit_1 : prop2cnf_entail_wit_1.
Axiom proof_of_prop2cnf_entail_wit_2 : prop2cnf_entail_wit_2.
Axiom proof_of_prop2cnf_entail_wit_3 : prop2cnf_entail_wit_3.
Axiom proof_of_prop2cnf_return_wit_1 : prop2cnf_return_wit_1.
Axiom proof_of_prop2cnf_return_wit_2 : prop2cnf_return_wit_2.
Axiom proof_of_prop2cnf_return_wit_3 : prop2cnf_return_wit_3.
Axiom proof_of_prop2cnf_partial_solve_wit_1 : prop2cnf_partial_solve_wit_1.
Axiom proof_of_prop2cnf_partial_solve_wit_2 : prop2cnf_partial_solve_wit_2.
Axiom proof_of_prop2cnf_partial_solve_wit_3 : prop2cnf_partial_solve_wit_3.
Axiom proof_of_prop2cnf_partial_solve_wit_4 : prop2cnf_partial_solve_wit_4.
Axiom proof_of_prop2cnf_partial_solve_wit_5 : prop2cnf_partial_solve_wit_5.
Axiom proof_of_prop2cnf_partial_solve_wit_6 : prop2cnf_partial_solve_wit_6.
Axiom proof_of_prop2cnf_partial_solve_wit_7 : prop2cnf_partial_solve_wit_7.
Axiom proof_of_prop2cnf_partial_solve_wit_8 : prop2cnf_partial_solve_wit_8.
Axiom proof_of_prop2cnf_partial_solve_wit_9 : prop2cnf_partial_solve_wit_9.
Axiom proof_of_prop2cnf_partial_solve_wit_10 : prop2cnf_partial_solve_wit_10.
Axiom proof_of_prop2cnf_partial_solve_wit_11 : prop2cnf_partial_solve_wit_11.
Axiom proof_of_prop2cnf_partial_solve_wit_12 : prop2cnf_partial_solve_wit_12.
Axiom proof_of_prop2cnf_partial_solve_wit_13 : prop2cnf_partial_solve_wit_13.
Axiom proof_of_prop2cnf_partial_solve_wit_14 : prop2cnf_partial_solve_wit_14.
Axiom proof_of_prop2cnf_partial_solve_wit_15 : prop2cnf_partial_solve_wit_15.
Axiom proof_of_prop2cnf_partial_solve_wit_16 : prop2cnf_partial_solve_wit_16.
Axiom proof_of_prop2cnf_partial_solve_wit_17 : prop2cnf_partial_solve_wit_17.
Axiom proof_of_prop2cnf_partial_solve_wit_18 : prop2cnf_partial_solve_wit_18.
Axiom proof_of_prop2cnf_partial_solve_wit_19_pure : prop2cnf_partial_solve_wit_19_pure.
Axiom proof_of_prop2cnf_partial_solve_wit_19 : prop2cnf_partial_solve_wit_19.
Axiom proof_of_prop2cnf_partial_solve_wit_20 : prop2cnf_partial_solve_wit_20.
Axiom proof_of_prop2cnf_partial_solve_wit_21 : prop2cnf_partial_solve_wit_21.
Axiom proof_of_prop2cnf_partial_solve_wit_22 : prop2cnf_partial_solve_wit_22.
Axiom proof_of_prop2cnf_partial_solve_wit_23 : prop2cnf_partial_solve_wit_23.
Axiom proof_of_prop2cnf_partial_solve_wit_24 : prop2cnf_partial_solve_wit_24.
Axiom proof_of_prop2cnf_partial_solve_wit_25 : prop2cnf_partial_solve_wit_25.
Axiom proof_of_prop2cnf_partial_solve_wit_26 : prop2cnf_partial_solve_wit_26.
Axiom proof_of_prop2cnf_partial_solve_wit_27 : prop2cnf_partial_solve_wit_27.
Axiom proof_of_prop2cnf_partial_solve_wit_28 : prop2cnf_partial_solve_wit_28.
Axiom proof_of_prop2cnf_partial_solve_wit_29 : prop2cnf_partial_solve_wit_29.
Axiom proof_of_prop2cnf_partial_solve_wit_30 : prop2cnf_partial_solve_wit_30.
Axiom proof_of_prop2cnf_partial_solve_wit_31 : prop2cnf_partial_solve_wit_31.
Axiom proof_of_prop2cnf_partial_solve_wit_32 : prop2cnf_partial_solve_wit_32.
Axiom proof_of_prop2cnf_partial_solve_wit_33 : prop2cnf_partial_solve_wit_33.
Axiom proof_of_prop2cnf_partial_solve_wit_34 : prop2cnf_partial_solve_wit_34.
Axiom proof_of_prop2cnf_which_implies_wit_1 : prop2cnf_which_implies_wit_1.
Axiom proof_of_prop2cnf_which_implies_wit_2 : prop2cnf_which_implies_wit_2.
Axiom proof_of_prop2cnf_which_implies_wit_3 : prop2cnf_which_implies_wit_3.
Axiom proof_of_prop2cnf_which_implies_wit_4 : prop2cnf_which_implies_wit_4.
Axiom proof_of_prop2cnf_which_implies_wit_5 : prop2cnf_which_implies_wit_5.
Axiom proof_of_prop2cnf_which_implies_wit_6 : prop2cnf_which_implies_wit_6.
Axiom proof_of_prop2cnf_which_implies_wit_7 : prop2cnf_which_implies_wit_7.
Axiom proof_of_prop2cnf_which_implies_wit_8 : prop2cnf_which_implies_wit_8.
Axiom proof_of_prop2cnf_which_implies_wit_9 : prop2cnf_which_implies_wit_9.
Axiom proof_of_prop2cnf_which_implies_wit_10 : prop2cnf_which_implies_wit_10.
Axiom proof_of_prop2cnf_which_implies_wit_11 : prop2cnf_which_implies_wit_11.
Axiom proof_of_prop2cnf_which_implies_wit_12 : prop2cnf_which_implies_wit_12.
Axiom proof_of_prop2cnf_which_implies_wit_13 : prop2cnf_which_implies_wit_13.
Axiom proof_of_prop2cnf_which_implies_wit_14 : prop2cnf_which_implies_wit_14.
Axiom proof_of_prop2cnf_which_implies_wit_15 : prop2cnf_which_implies_wit_15.
Axiom proof_of_prop2cnf_which_implies_wit_16 : prop2cnf_which_implies_wit_16.
Axiom proof_of_prop2cnf_which_implies_wit_17 : prop2cnf_which_implies_wit_17.
Axiom proof_of_prop2cnf_which_implies_wit_18 : prop2cnf_which_implies_wit_18.
Axiom proof_of_prop2cnf_which_implies_wit_19 : prop2cnf_which_implies_wit_19.
Axiom proof_of_prop2cnf_which_implies_wit_20 : prop2cnf_which_implies_wit_20.
Axiom proof_of_prop2cnf_which_implies_wit_21 : prop2cnf_which_implies_wit_21.
Axiom proof_of_prop2cnf_which_implies_wit_22 : prop2cnf_which_implies_wit_22.
Axiom proof_of_prop2cnf_which_implies_wit_23 : prop2cnf_which_implies_wit_23.
Axiom proof_of_prop2cnf_which_implies_wit_24 : prop2cnf_which_implies_wit_24.
Axiom proof_of_prop2cnf_which_implies_wit_25 : prop2cnf_which_implies_wit_25.
Axiom proof_of_prop2cnf_which_implies_wit_26 : prop2cnf_which_implies_wit_26.
Axiom proof_of_prop2cnf_which_implies_wit_27 : prop2cnf_which_implies_wit_27.
Axiom proof_of_prop2cnf_which_implies_wit_28 : prop2cnf_which_implies_wit_28.
Axiom proof_of_prop2cnf_which_implies_wit_29 : prop2cnf_which_implies_wit_29.

End VC_Correct.
