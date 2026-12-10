From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.sll_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module merge_sort3.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End merge_sort3.
Module merge_sort2.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End merge_sort2.
Module length.
Definition default : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll x l )))
  F.
End length.
Module insertion_sort.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End insertion_sort.
Module merge_sort.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((mergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End merge_sort.
Module split_rec.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v (@nil Z) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.
End split_rec.
Module merge.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (s2: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  (sll x s1 )
  **  (sll y s2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll retval s3 )))
  F.
End merge.
End Specs.

Module FnPtrSpec.
Module merge_sort3.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.high_level_spec.
End merge_sort3.
Module merge_sort2.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.high_level_spec.
End merge_sort2.
Module length.
Definition default : Assertion :=
  func_ptr_spec ( &( "length" ) ) Specs.length.default.
End length.
Module insertion_sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "insertion_sort" ) ) Specs.insertion_sort.default.
End insertion_sort.
Module merge_sort.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.high_level_spec.
End merge_sort.
Module split_rec.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.high_level_spec.
End split_rec.
Module merge.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End merge.
End FnPtrSpec.

(*----- Function merge -----*)

Definition merge_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_entail_wit_1 :=
(
forall (s1: (@list Z)) (s2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )),
  ((( &( "ret" ) )) # Ptr  |->_)
  **  (sll x s1 )
  **  (sll y s2 )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  ((( &( "ret" ) )) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) ( &( "ret" ) ) l3 )
) \/
(
forall (s1: (@list Z)) (s2: (@list Z)) (X: ((@list Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (s1) (s2) ((@nil Z))) X ) ”
  &&  emp
).

Definition merge_entail_wit_1_split_goal_1 :=
forall (s1: (@list Z)) (s2: (@list Z)) (X: ((@list Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (s1) (s2) ((@nil Z))) X )
.

Definition merge_entail_wit_2_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z) (l2_new: (@list Z)) (y_data: Z) (y_next: Z)  (PreH1 : (x_data < y_data)) (PreH2 : (l2 = ((@cons Z) (y_data) (l2_new)))) (PreH3 : (l1 = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (y <> 0)) (PreH5 : (x <> 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> y_data)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_next)
  **  (sll y_next l2_new )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll x_next l1_2 )
  **  (sll y l2_2 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) &((x)  # "list" ->ₛ "next") l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z) (l1_new: (@list Z)) (x_data: Z) (l2_new: (@list Z)) (y_data: Z)  (PreH1 : (x_data <= INT_MAX)) (PreH2 : (x_data >= INT_MIN)) (PreH3 : (x_data < y_data)) (PreH4 : (l2 = ((@cons Z) (y_data) (l2_new)))) (PreH5 : (l1 = ((@cons Z) (x_data) (l1_new)))) (PreH6 : (y <> 0)) (PreH7 : (x <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_new) (((@cons Z) (y_data) (l2_new))) (l3_2)) X ) ”
  &&  (sllbseg ( &( "ret" ) ) &((x)  # "list" ->ₛ "next") l3_2 )
).

Definition merge_entail_wit_2_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z) (l2_new: (@list Z)) (y_data: Z) (y_next: Z)  (PreH1 : (x_data >= y_data)) (PreH2 : (l2 = ((@cons Z) (y_data) (l2_new)))) (PreH3 : (l1 = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (y <> 0)) (PreH5 : (x <> 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> y_data)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_next)
  **  (sll y_next l2_new )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y_next l2_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) &((y)  # "list" ->ₛ "next") l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z) (l1_new: (@list Z)) (x_data: Z) (l2_new: (@list Z)) (y_data: Z)  (PreH1 : (y_data <= INT_MAX)) (PreH2 : (y_data >= INT_MIN)) (PreH3 : (x_data >= y_data)) (PreH4 : (l2 = ((@cons Z) (y_data) (l2_new)))) (PreH5 : (l1 = ((@cons Z) (x_data) (l1_new)))) (PreH6 : (y <> 0)) (PreH7 : (x <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> y_data)
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (((@cons Z) (x_data) (l1_new))) (l2_new) (l3_2)) X ) ”
  &&  (sllbseg ( &( "ret" ) ) &((y)  # "list" ->ₛ "next") l3_2 )
).

Definition merge_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (ret: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sllseg ret y l3 )
  **  (sll x l1 )
  **  (sll y l2 )
|--
  EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll ret s3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (ret: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sllseg ret y l3 )
  **  (sll x l1 )
  **  (sll y l2 )
|--
  EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll ret s3 )
).

Definition merge_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (ret: Z)  (PreH1 : (y = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sllseg ret x l3 )
  **  (sll x l1 )
  **  (sll y l2 )
|--
  EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll ret s3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (ret: Z)  (PreH1 : (y = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sllseg ret x l3 )
  **  (sll x l1 )
  **  (sll y l2 )
|--
  EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll ret s3 )
).

Definition merge_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (x <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
.

Definition merge_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (l1 = ((@cons Z) (x_data) (l1_new)))) (PreH2 : (y <> 0)) (PreH3 : (x <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
  **  (sll y l2 )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (y <> 0) ”
  &&  “ (l1 = ((@cons Z) (x_data) (l1_new))) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  (sll y l2 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
.

Definition merge_partial_solve_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (y = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (y = 0) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
  **  (sll x l1 )
  **  (sll y l2 )
.

Definition merge_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  “ (x = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
  **  (sll x l1 )
  **  (sll y l2 )
.

Definition merge_which_implies_wit_1 :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
|--
  EX (l1_new: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (l1 = ((@cons Z) (x_data) (l1_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
.

Definition merge_which_implies_wit_2 :=
forall (l2: (@list Z)) (y: Z)  (PreH1 : (y <> 0)),
  (sll y l2 )
|--
  EX (l2_new: (@list Z))  (y_data: Z)  (y_next: Z) ,
  “ (l2 = ((@cons Z) (y_data) (l2_new))) ”
  &&  ((&((y)  # "list" ->ₛ "data")) # Int  |-> y_data)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_next)
  **  (sll y_next l2_new )
.

Definition merge_which_implies_wit_3 :=
(
forall (l3: (@list Z)) (u: Z) (t: Z) ,
  ((t) # Ptr  |-> u)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (ret: Z) ,
  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sllseg ret u l3 )
) \/
(
forall (l3: (@list Z)) (u: Z) (t: Z) ,
  ((t) # Ptr  |-> u)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (ret: Z) ,
  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sllseg ret u l3 )
).

(*----- Function split_rec -----*)

Definition split_rec_safety_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (p_v: Z) (q_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_rec_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (p_v: Z) (q_v: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
  &&  emp
).

Definition split_rec_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
.

Definition split_rec_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  TT && emp 
.

Definition split_rec_return_wit_2 :=
(
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z)) (p_v: Z) (q_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (x <> 0)),
  ((q) # Ptr  |-> p_v)
  **  (sll p_v s1 )
  **  ((p) # Ptr  |-> q_v)
  **  (sll q_v s2 )
|--
  EX (s1_2: (@list Z))  (s2_2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1_2 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2_2 )
) \/
(
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (x <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s2) (s1)))) X ) ”
  &&  emp
).

Definition split_rec_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (x <> 0)),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s2) (s1)))) X )
.

Definition split_rec_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (p_v: Z) (q_v: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
.

Definition split_rec_partial_solve_wit_2 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (l = ((@cons Z) (x_data) (l_new)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> p_v)
  **  (sll x_next l_new )
  **  ((p) # Ptr  |-> x)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  “ (x <> 0) ”
  &&  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  (sll x_next l_new )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
.

Definition split_rec_partial_solve_wit_3 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (q_v: Z) (l_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (x <> 0)),
  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  (sll x_next l_new )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  “ (x <> 0) ”
  &&  (sll x_next l_new )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
  **  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
.

Definition split_rec_which_implies_wit_1 :=
forall (l: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l )
|--
  EX (l_new: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l_new )
.

Definition split_rec_which_implies_wit_2 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l_new: (@list Z)) (x_data: Z) (p: Z) (p_v: Z) (t: Z) (p_v_next: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  ((p) # Ptr  |-> p_v)
  **  ((&((p_v)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((p_v)  # "list" ->ₛ "next")) # Ptr  |-> p_v_next)
  **  (sll p_v_next l1 )
  **  (sll t l_new )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x_data) (l1)) )
  **  (sll t l_new )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l_new: (@list Z)) (x_data: Z) (p_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  emp
).

Definition split_rec_which_implies_wit_2_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l_new: (@list Z)) (x_data: Z) (p_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )
.

(*----- Function merge_sort -----*)

Definition merge_sort_safety_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort_safety_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  ((( &( "p" ) )) # Ptr  |-> 0)
  **  (sll 0 (@nil Z) )
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (s1: (@list Z)) (s2: (@list Z)) (p_v: Z) (q_v: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  ((( &( "p" ) )) # Ptr  |-> p_v)
  **  (sll p_v s1 )
  **  ((( &( "q" ) )) # Ptr  |-> q_v)
  **  (sll q_v s2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort_entail_wit_1 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll 0 (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  (sll x l )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )
.

Definition merge_sort_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (p_v: Z) (q_v: Z)  (PreH1 : (q_v <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  (sll p_v s1 )
  **  (sll q_v s2 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll p_v l1 )
  **  (sll q_v l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (q_v: Z)  (PreH1 : (q_v <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (q_v: Z)  (PreH1 : (q_v <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X )
.

Definition merge_sort_entail_wit_3 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (l2: (@list Z)) (retval: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q_v <> 0)),
  (sll retval l0 )
  **  (sll q_v l2 )
|--
  EX (l1: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll retval l1 )
  **  (sll q_v l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q_v <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_3_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q_v <> 0)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X )
.

Definition merge_sort_entail_wit_4 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (retval: Z) (l1: (@list Z)) (retval_2: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q_v <> 0)),
  (sll retval_2 l0 )
  **  (sll retval l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1_2) (l2)) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll retval l1_2 )
  **  (sll retval_2 l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q_v <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_4_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q_v <> 0)),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X )
.

Definition merge_sort_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (retval: Z) (s3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )) (PreH2 : (q_v <> 0)),
  (sll retval s3 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )
.

Definition merge_sort_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (p_v: Z) (q_v: Z)  (PreH1 : (q_v = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  (sll p_v s1 )
  **  (sll q_v s2 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll p_v l0 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (q_v: Z)  (PreH1 : (q_v = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  (sll q_v s2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X ) ”
  &&  emp
).

Definition merge_sort_return_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (q_v: Z)  (PreH1 : (q_v = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  (sll q_v s2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X ) ”
.

Definition merge_sort_return_wit_2_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (s1: (@list Z)) (s2: (@list Z)) (q_v: Z)  (PreH1 : (q_v = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )),
  (sll q_v s2 )
|--
  TT && emp 
.

Definition merge_sort_partial_solve_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort_partial_solve_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll 0 (@nil Z) )
  **  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort_partial_solve_wit_3_pure :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
).

Definition merge_sort_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
.

Definition merge_sort_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  (sll x l )
  **  (sll 0 (@nil Z) )
  **  (sll 0 (@nil Z) )
.

Definition merge_sort_partial_solve_wit_3 := merge_sort_partial_solve_wit_3_pure -> merge_sort_partial_solve_wit_3_aux.

Definition merge_sort_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X )) (PreH2 : (q_v <> 0)),
  (sll p_v l1 )
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll p_v l1 )
  **  (sll q_v l2 )
.

Definition merge_sort_partial_solve_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )) (PreH2 : (q_v <> 0)),
  (sll retval l1 )
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll q_v l2 )
  **  (sll retval l1 )
.

Definition merge_sort_partial_solve_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (q_v: Z) (retval: Z) (retval_2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X )) (PreH2 : (q_v <> 0)),
  (sll retval l1 )
  **  (sll retval_2 l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ (q_v <> 0) ”
  &&  (sll retval l1 )
  **  (sll retval_2 l2 )
.

Definition merge_sort_which_implies_wit_1 :=
forall (p: Z)  (PreH1 : (p = 0)),
  TT && emp 
|--
  (sll p (@nil Z) )
.

Definition merge_sort_which_implies_wit_2 :=
forall (q: Z)  (PreH1 : (q = 0)),
  TT && emp 
|--
  (sll q (@nil Z) )
.

(*----- Function merge_sort3 -----*)

Definition merge_sort3_safety_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition merge_sort3_safety_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort3_safety_wit_3 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  ((( &( "p" ) )) # Ptr  |-> 0)
  **  (sll 0 (@nil Z) )
  **  (sll x l )
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort3_entail_wit_1 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll 0 (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )
.

Definition merge_sort3_entail_wit_2 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (s1: (@list Z)) (s2: (@list Z)) (p_v: Z) (q_v: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll p_v s1 )
  **  (sll q_v s2 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll p_v l1 )
  **  (sll q_v l2 )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X )
.

Definition merge_sort3_entail_wit_3 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (q_v: Z) (l2: (@list Z)) (retval_2: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll retval_2 l0 )
  **  (sll q_v l2 )
|--
  EX (l1: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1 )
  **  (sll q_v l2_2 )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X )
.

Definition merge_sort3_entail_wit_4 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (retval_2: Z) (l1: (@list Z)) (retval_3: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll retval_3 l0 )
  **  (sll retval_2 l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1_2) (l2)) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1_2 )
  **  (sll retval_3 l2 )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X )
.

Definition merge_sort3_return_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (retval_2: Z) (s3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll retval_2 s3 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval_2 l0 )
.

Definition merge_sort3_return_wit_2 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (retval_2: Z) (l0: (@list Z))  (PreH1 : (Permutation l l0 )) (PreH2 : (incr l0 )) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Z) (l)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll retval_2 l0 )
|--
  EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X ) ”
  &&  (sll retval_2 l0_2 )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l0: (@list Z))  (PreH1 : (Permutation l l0 )) (PreH2 : (incr l0 )) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Z) (l)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  emp
).

Definition merge_sort3_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l0: (@list Z))  (PreH1 : (Permutation l l0 )) (PreH2 : (incr l0 )) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Z) (l)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X )
.

Definition merge_sort3_partial_solve_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
|--
  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort3_partial_solve_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval <= 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
|--
  “ (retval <= 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort3_partial_solve_wit_3 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort3_partial_solve_wit_4 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll 0 (@nil Z) )
  **  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )
.

Definition merge_sort3_partial_solve_wit_5_pure :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  (sll x l )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  (sll x l )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
).

Definition merge_sort3_partial_solve_wit_5_pure_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "q" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> 0)
  **  (sll x l )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
.

Definition merge_sort3_partial_solve_wit_5_aux :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )
  **  (sll 0 (@nil Z) )
  **  (sll 0 (@nil Z) )
.

Definition merge_sort3_partial_solve_wit_5 := merge_sort3_partial_solve_wit_5_pure -> merge_sort3_partial_solve_wit_5_aux.

Definition merge_sort3_partial_solve_wit_6 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (p_v: Z) (q_v: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll p_v l1 )
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll p_v l1 )
  **  (sll q_v l2 )
.

Definition merge_sort3_partial_solve_wit_7 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (q_v: Z) (retval_2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll retval_2 l1 )
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll q_v l2 )
  **  (sll retval_2 l1 )
.

Definition merge_sort3_partial_solve_wit_8 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (retval_2: Z) (retval_3: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X )) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll retval_2 l1 )
  **  (sll retval_3 l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ (retval > 8) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1 )
  **  (sll retval_3 l2 )
.

Definition merge_sort3_which_implies_wit_1 :=
forall (p: Z)  (PreH1 : (p = 0)),
  TT && emp 
|--
  (sll p (@nil Z) )
.

Definition merge_sort3_which_implies_wit_2 :=
forall (q: Z)  (PreH1 : (q = 0)),
  TT && emp 
|--
  (sll q (@nil Z) )
.

(* Shallow FunAssertion specs for merge_sort3. *)
Definition merge_sort3_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort3_low_level_spec : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort3_low_level_spec_aux : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort3_high_level_spec : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort3_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l: (@list Z)) (c: ((@list Z) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (x: Z) ,
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l ))
|--
EX (l_2: (@list Z)) (X_2: ((@list Z) -> (unit -> Prop))) ,
  (“ (((@Zlength Z) (l_2)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l_2)) X_2 ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X_2 ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
.

Definition merge_sort3_low_level_spec_entail_high_level_spec :=
forall (l: (@list Z)) (x: Z) ,
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l ))
|--
EX (l_2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) ,
  (“ (((@Zlength Z) (l_2)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l_2)) X ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
.

(* Shallow FunAssertion specs for merge_sort2. *)
Definition merge_sort2_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort2_low_level_spec : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_low_level_spec_aux : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_high_level_spec : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l: (@list Z)) (c: ((@list Z) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (x: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l ))
|--
EX (l_2: (@list Z)) (X_2: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l_2)) X_2 ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X_2 ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
.

Definition merge_sort2_low_level_spec_entail_high_level_spec :=
forall (l: (@list Z)) (x: Z) ,
  ((sll x l ))
|--
EX (l_2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l_2)) X ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
.

(* Shallow FunAssertion specs for merge_sort. *)
Definition merge_sort_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort_low_level_spec : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_low_level_spec_aux : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((mergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_high_level_spec : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l: (@list Z)) (c: ((@list Z) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (x: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((mergesortrec (l))) (c)) X ) ”
  &&  (sll x l ))
|--
EX (l_2: (@list Z)) (X_2: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l_2)) X_2 ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X_2 ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
.

Definition merge_sort_low_level_spec_entail_high_level_spec :=
forall (l: (@list Z)) (x: Z) ,
  ((sll x l ))
|--
EX (l_2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l_2)) X ) ”
  &&  (sll x l_2 ))
  **
  (ALL (retval: Z),
  (EX (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0_2)) X ) ”
  &&  (sll retval l0_2 ))
  -*
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
.

(* Shallow FunAssertion specs for split_rec. *)
Definition split_rec_sig : FuncSig := ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype.

Definition split_rec_low_level_spec : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.

Definition split_rec_low_level_spec_aux : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.

Definition split_rec_high_level_spec : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v (@nil Z) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
  F.

Definition split_rec_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) ,
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v l1 )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 ))
|--
EX (l_2: (@list Z)) (l1_2: (@list Z)) (l2_2: (@list Z)) (X_2: (((@list Z) * (@list Z)) -> (unit -> Prop))) ,
  (EX (p_v_3: Z)  (q_v_3: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X_2 ) ”
  &&  (sll x l_2 )
  **  ((p) # Ptr  |-> p_v_3)
  **  (sll p_v_3 l1_2 )
  **  ((q) # Ptr  |-> q_v_3)
  **  (sll q_v_3 l2_2 ))
  **
  (  (EX (s1_2: (@list Z))  (s2_2: (@list Z))  (p_v_4: Z)  (q_v_4: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X_2 ) ”
  &&  ((p) # Ptr  |-> p_v_4)
  **  (sll p_v_4 s1_2 )
  **  ((q) # Ptr  |-> q_v_4)
  **  (sll q_v_4 s2_2 ))
  -*
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
.

Definition split_rec_low_level_spec_entail_high_level_spec :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) ,
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v (@nil Z) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v (@nil Z) ))
|--
EX (l_2: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X_2: (((@list Z) * (@list Z)) -> (unit -> Prop))) ,
  (EX (p_v_3: Z)  (q_v_3: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1) (l2)) X_2 ) ”
  &&  (sll x l_2 )
  **  ((p) # Ptr  |-> p_v_3)
  **  (sll p_v_3 l1 )
  **  ((q) # Ptr  |-> q_v_3)
  **  (sll q_v_3 l2 ))
  **
  (  (EX (s1_2: (@list Z))  (s2_2: (@list Z))  (p_v_4: Z)  (q_v_4: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X_2 ) ”
  &&  ((p) # Ptr  |-> p_v_4)
  **  (sll p_v_4 s1_2 )
  **  ((q) # Ptr  |-> q_v_4)
  **  (sll q_v_4 s2_2 ))
  -*
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_merge_safety_wit_1 : merge_safety_wit_1.
Axiom proof_of_merge_safety_wit_2 : merge_safety_wit_2.
Axiom proof_of_merge_safety_wit_3 : merge_safety_wit_3.
Axiom proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Axiom proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1.
Axiom proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2.
Axiom proof_of_merge_return_wit_1 : merge_return_wit_1.
Axiom proof_of_merge_return_wit_2 : merge_return_wit_2.
Axiom proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1.
Axiom proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2.
Axiom proof_of_merge_partial_solve_wit_3 : merge_partial_solve_wit_3.
Axiom proof_of_merge_partial_solve_wit_4 : merge_partial_solve_wit_4.
Axiom proof_of_merge_which_implies_wit_1 : merge_which_implies_wit_1.
Axiom proof_of_merge_which_implies_wit_2 : merge_which_implies_wit_2.
Axiom proof_of_merge_which_implies_wit_3 : merge_which_implies_wit_3.
Axiom proof_of_split_rec_safety_wit_1 : split_rec_safety_wit_1.
Axiom proof_of_split_rec_return_wit_1 : split_rec_return_wit_1.
Axiom proof_of_split_rec_return_wit_2 : split_rec_return_wit_2.
Axiom proof_of_split_rec_partial_solve_wit_1 : split_rec_partial_solve_wit_1.
Axiom proof_of_split_rec_partial_solve_wit_2 : split_rec_partial_solve_wit_2.
Axiom proof_of_split_rec_partial_solve_wit_3 : split_rec_partial_solve_wit_3.
Axiom proof_of_split_rec_which_implies_wit_1 : split_rec_which_implies_wit_1.
Axiom proof_of_split_rec_which_implies_wit_2 : split_rec_which_implies_wit_2.
Axiom proof_of_merge_sort_safety_wit_1 : merge_sort_safety_wit_1.
Axiom proof_of_merge_sort_safety_wit_2 : merge_sort_safety_wit_2.
Axiom proof_of_merge_sort_safety_wit_3 : merge_sort_safety_wit_3.
Axiom proof_of_merge_sort_entail_wit_1 : merge_sort_entail_wit_1.
Axiom proof_of_merge_sort_entail_wit_2 : merge_sort_entail_wit_2.
Axiom proof_of_merge_sort_entail_wit_3 : merge_sort_entail_wit_3.
Axiom proof_of_merge_sort_entail_wit_4 : merge_sort_entail_wit_4.
Axiom proof_of_merge_sort_return_wit_1 : merge_sort_return_wit_1.
Axiom proof_of_merge_sort_return_wit_2 : merge_sort_return_wit_2.
Axiom proof_of_merge_sort_partial_solve_wit_1 : merge_sort_partial_solve_wit_1.
Axiom proof_of_merge_sort_partial_solve_wit_2 : merge_sort_partial_solve_wit_2.
Axiom proof_of_merge_sort_partial_solve_wit_3_pure : merge_sort_partial_solve_wit_3_pure.
Axiom proof_of_merge_sort_partial_solve_wit_3 : merge_sort_partial_solve_wit_3.
Axiom proof_of_merge_sort_partial_solve_wit_4 : merge_sort_partial_solve_wit_4.
Axiom proof_of_merge_sort_partial_solve_wit_5 : merge_sort_partial_solve_wit_5.
Axiom proof_of_merge_sort_partial_solve_wit_6 : merge_sort_partial_solve_wit_6.
Axiom proof_of_merge_sort_which_implies_wit_1 : merge_sort_which_implies_wit_1.
Axiom proof_of_merge_sort_which_implies_wit_2 : merge_sort_which_implies_wit_2.
Axiom proof_of_merge_sort3_safety_wit_1 : merge_sort3_safety_wit_1.
Axiom proof_of_merge_sort3_safety_wit_2 : merge_sort3_safety_wit_2.
Axiom proof_of_merge_sort3_safety_wit_3 : merge_sort3_safety_wit_3.
Axiom proof_of_merge_sort3_entail_wit_1 : merge_sort3_entail_wit_1.
Axiom proof_of_merge_sort3_entail_wit_2 : merge_sort3_entail_wit_2.
Axiom proof_of_merge_sort3_entail_wit_3 : merge_sort3_entail_wit_3.
Axiom proof_of_merge_sort3_entail_wit_4 : merge_sort3_entail_wit_4.
Axiom proof_of_merge_sort3_return_wit_1 : merge_sort3_return_wit_1.
Axiom proof_of_merge_sort3_return_wit_2 : merge_sort3_return_wit_2.
Axiom proof_of_merge_sort3_partial_solve_wit_1 : merge_sort3_partial_solve_wit_1.
Axiom proof_of_merge_sort3_partial_solve_wit_2 : merge_sort3_partial_solve_wit_2.
Axiom proof_of_merge_sort3_partial_solve_wit_3 : merge_sort3_partial_solve_wit_3.
Axiom proof_of_merge_sort3_partial_solve_wit_4 : merge_sort3_partial_solve_wit_4.
Axiom proof_of_merge_sort3_partial_solve_wit_5_pure : merge_sort3_partial_solve_wit_5_pure.
Axiom proof_of_merge_sort3_partial_solve_wit_5 : merge_sort3_partial_solve_wit_5.
Axiom proof_of_merge_sort3_partial_solve_wit_6 : merge_sort3_partial_solve_wit_6.
Axiom proof_of_merge_sort3_partial_solve_wit_7 : merge_sort3_partial_solve_wit_7.
Axiom proof_of_merge_sort3_partial_solve_wit_8 : merge_sort3_partial_solve_wit_8.
Axiom proof_of_merge_sort3_which_implies_wit_1 : merge_sort3_which_implies_wit_1.
Axiom proof_of_merge_sort3_which_implies_wit_2 : merge_sort3_which_implies_wit_2.
Axiom proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : merge_sort3_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort3_low_level_spec_entail_high_level_spec : merge_sort3_low_level_spec_entail_high_level_spec.
Axiom proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : merge_sort2_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort2_low_level_spec_entail_high_level_spec : merge_sort2_low_level_spec_entail_high_level_spec.
Axiom proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : merge_sort_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort_low_level_spec_entail_high_level_spec : merge_sort_low_level_spec_entail_high_level_spec.
Axiom proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : split_rec_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_split_rec_low_level_spec_entail_high_level_spec : split_rec_low_level_spec_entail_high_level_spec.

End VC_Correct.
