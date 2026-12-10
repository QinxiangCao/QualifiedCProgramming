From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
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
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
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

Definition merge_entail_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l1_new: (@list Z))  (l2_new: (@list Z))  (xdata: Z)  (ydata: Z)  (xnext: Z)  (ynext: Z) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (l1_2 = ((@cons Z) (xdata) (l1_new))) ”
  &&  “ (l2_2 = ((@cons Z) (ydata) (l2_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> xdata)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> ydata)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xnext)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> ynext)
  **  (sll xnext l1_new )
  **  (sll ynext l2_new )
  **  ((t) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) t l3_2 )
.

Definition merge_entail_wit_3_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l1_new: (@list Z)) (l2_new: (@list Z)) (xdata: Z) (ydata: Z) (xnext: Z) (ynext: Z) (x: Z) (y: Z) (t: Z)  (PreH1 : (xdata < ydata)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (x <> 0)) (PreH4 : (y <> 0)) (PreH5 : (l1 = ((@cons Z) (xdata) (l1_new)))) (PreH6 : (l2 = ((@cons Z) (ydata) (l2_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> xdata)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> ydata)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xnext)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> ynext)
  **  (sll xnext l1_new )
  **  (sll ynext l2_new )
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll xnext l1_2 )
  **  (sll y l2_2 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) &((x)  # "list" ->ₛ "next") l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l1_new: (@list Z)) (l2_new: (@list Z)) (xdata: Z) (ydata: Z) (x: Z) (y: Z) (t: Z)  (PreH1 : (xdata <= INT_MAX)) (PreH2 : (xdata >= INT_MIN)) (PreH3 : (xdata < ydata)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (x <> 0)) (PreH6 : (y <> 0)) (PreH7 : (l1 = ((@cons Z) (xdata) (l1_new)))) (PreH8 : (l2 = ((@cons Z) (ydata) (l2_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> xdata)
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_new) (((@cons Z) (ydata) (l2_new))) (l3_2)) X ) ”
  &&  (sllbseg ( &( "ret" ) ) &((x)  # "list" ->ₛ "next") l3_2 )
).

Definition merge_entail_wit_3_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l1_new: (@list Z)) (l2_new: (@list Z)) (xdata: Z) (ydata: Z) (xnext: Z) (ynext: Z) (x: Z) (y: Z) (t: Z)  (PreH1 : (xdata >= ydata)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (x <> 0)) (PreH4 : (y <> 0)) (PreH5 : (l1 = ((@cons Z) (xdata) (l1_new)))) (PreH6 : (l2 = ((@cons Z) (ydata) (l2_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> xdata)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> ydata)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xnext)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> ynext)
  **  (sll xnext l1_new )
  **  (sll ynext l2_new )
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll ynext l2_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |->_)
  **  (sllbseg ( &( "ret" ) ) &((y)  # "list" ->ₛ "next") l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l1_new: (@list Z)) (l2_new: (@list Z)) (xdata: Z) (ydata: Z) (x: Z) (y: Z) (t: Z)  (PreH1 : (ydata <= INT_MAX)) (PreH2 : (ydata >= INT_MIN)) (PreH3 : (xdata >= ydata)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (x <> 0)) (PreH6 : (y <> 0)) (PreH7 : (l1 = ((@cons Z) (xdata) (l1_new)))) (PreH8 : (l2 = ((@cons Z) (ydata) (l2_new)))),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> ydata)
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (((@cons Z) (xdata) (l1_new))) (l2_new) (l3_2)) X ) ”
  &&  (sllbseg ( &( "ret" ) ) &((y)  # "list" ->ₛ "next") l3_2 )
).

Definition merge_entail_wit_4_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (s3: (@list Z))  (ret: Z) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sll ret s3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> y)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (s3: (@list Z))  (ret: Z) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sll ret s3 )
).

Definition merge_entail_wit_4_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (y = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (s3: (@list Z))  (ret: Z) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sll ret s3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (t: Z)  (PreH1 : (y = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  ((t) # Ptr  |-> x)
  **  (sllbseg ( &( "ret" ) ) t l3 )
|--
  EX (s3: (@list Z))  (ret: Z) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (sll ret s3 )
).

Definition merge_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (s3: (@list Z)) (ret: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )),
  (sll ret s3 )
|--
  EX (s3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3_2)) X ) ”
  &&  (sll ret s3_2 )
.

(*----- Function split_rec -----*)

Definition split_rec_safety_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_rec_entail_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  EX (l_new: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x_next l_new )
  **  (sll pv l1 )
  **  (sll qv l2 )
.

Definition split_rec_entail_wit_2 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z) (l_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> pv)
  **  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> qv)
  **  (sll x_next l_new )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  EX (l_new_2: (@list Z))  (x_data_2: Z) ,
  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new_2) (l2) (((@cons Z) (x_data_2) (l1))))) (reversepair)) X ) ”
  &&  “ (l = ((@cons Z) (x_data_2) (l_new_2))) ”
  &&  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> qv)
  **  (sll x ((@cons Z) (x_data_2) (l1)) )
  **  (sll x_next l_new_2 )
  **  (sll qv l2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  emp
).

Definition split_rec_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )
.

Definition split_rec_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )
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
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z)) (pv': Z) (qv': Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  ((q) # Ptr  |-> pv')
  **  ((p) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )
|--
  EX (s1_2: (@list Z))  (s2_2: (@list Z))  (pv'_2: Z)  (qv'_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X ) ”
  &&  ((p) # Ptr  |-> pv'_2)
  **  ((q) # Ptr  |-> qv'_2)
  **  (sll pv'_2 s1_2 )
  **  (sll qv'_2 s2_2 )
) \/
(
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s2) (s1)))) X ) ”
  &&  emp
).

Definition split_rec_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (l_new: (@list Z)) (x_data: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit ((@list Z) * (@list Z)))) (reversepair) ((maketuple (s1) (s2)))) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s2) (s1)))) X )
.

Definition split_rec_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (qv: Z) (x: Z) (p: Z) (q: Z) (l_new: (@list Z)) (x_data: Z) (t: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))),
  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> qv)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  (sll t l_new )
  **  (sll qv l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l_new))) ”
  &&  ((q) # Ptr  |-> qv)
  **  ((p) # Ptr  |-> x)
  **  (sll t l_new )
  **  (sll qv l2 )
  **  (sll x ((@cons Z) (x_data) (l1)) )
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
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  (sll p (@nil Z) )
  **  (sll x l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (pv': Z) (qv': Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (q = 0)) (PreH3 : (p = 0)) (PreH4 : (p = 0)) (PreH5 : (q = 0)),
  ((( &( "p" ) )) # Ptr  |-> pv')
  **  ((( &( "q" ) )) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort_entail_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll 0 (@nil Z) )
  **  (sll x l )
.

Definition merge_sort_entail_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll p (@nil Z) )
  **  (sll x l )
|--
  “ (p = 0) ”
  &&  “ (0 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll p (@nil Z) )
  **  (sll 0 (@nil Z) )
  **  (sll x l )
.

Definition merge_sort_entail_wit_3 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ (p = 0) ”
  &&  “ (q = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )
.

Definition merge_sort_entail_wit_4 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (pv': Z) (qv': Z)  (PreH1 : (qv' <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  (sll pv' s1 )
  **  (sll qv' s2 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (qv' <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  (sll pv' l1 )
  **  (sll qv' l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (qv': Z)  (PreH1 : (qv' <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_4_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (qv': Z)  (PreH1 : (qv' <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X )
.

Definition merge_sort_entail_wit_5 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (q: Z) (retval: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q <> 0)),
  (sll retval l0 )
  **  (sll q l2 )
|--
  EX (l1: (@list Z))  (l2_2: (@list Z)) ,
  “ (q <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  (sll retval l1 )
  **  (sll q l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (q: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_5_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (q: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc1 (l2))) (l0)) X )) (PreH2 : (q <> 0)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X )
.

Definition merge_sort_entail_wit_6 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (q: Z) (p: Z) (retval: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q <> 0)),
  (sll retval l0 )
  **  (sll p l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1_2) (l2)) X ) ”
  &&  (sll p l1_2 )
  **  (sll retval l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (q: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X ) ”
  &&  emp
).

Definition merge_sort_entail_wit_6_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (q: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )) (PreH2 : (q <> 0)),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X )
.

Definition merge_sort_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (s3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )),
  (sll retval s3 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )
.

Definition merge_sort_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (pv': Z) (qv': Z)  (PreH1 : (qv' = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  (sll pv' s1 )
  **  (sll qv' s2 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll pv' l0 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (qv': Z)  (PreH1 : (qv' = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  (sll qv' s2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X ) ”
  &&  emp
).

Definition merge_sort_return_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (qv': Z)  (PreH1 : (qv' = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  (sll qv' s2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X ) ”
.

Definition merge_sort_return_wit_2_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (qv': Z)  (PreH1 : (qv' = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH3 : (q = 0)) (PreH4 : (p = 0)) (PreH5 : (p = 0)) (PreH6 : (q = 0)),
  (sll qv' s2 )
|--
  TT && emp 
.

Definition merge_sort_partial_solve_wit_1_pure :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
).

Definition merge_sort_partial_solve_wit_1_pure_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
.

Definition merge_sort_partial_solve_wit_1_aux :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X )),
  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (mergesortrec_loc0)) X ) ”
  &&  “ (q = 0) ”
  &&  “ (p = 0) ”
  &&  “ (p = 0) ”
  &&  “ (q = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (mergesortrec_loc0)) X ) ”
  &&  (sll x l )
  **  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
.

Definition merge_sort_partial_solve_wit_1 := merge_sort_partial_solve_wit_1_pure -> merge_sort_partial_solve_wit_1_aux.

Definition merge_sort_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (q: Z) (p: Z)  (PreH1 : (q <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  “ (q <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X ) ”
  &&  (sll p l1 )
  **  (sll q l2 )
.

Definition merge_sort_partial_solve_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (q: Z) (p: Z)  (PreH1 : (q <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (q <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  (sll q l2 )
  **  (sll p l1 )
.

Definition merge_sort_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  (sll p l1 )
  **  (sll q l2 )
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
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (8 < ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  (sll p (@nil Z) )
  **  (sll x l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_sort3_entail_wit_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (retval: Z)  (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll x l )
|--
  “ (0 = 0) ”
  &&  “ (8 < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll 0 (@nil Z) )
  **  (sll x l )
.

Definition merge_sort3_entail_wit_2 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (8 < ((@Zlength Z) (l)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll p (@nil Z) )
  **  (sll x l )
|--
  “ (p = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (8 < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll p (@nil Z) )
  **  (sll 0 (@nil Z) )
  **  (sll x l )
.

Definition merge_sort3_entail_wit_3 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : (8 < ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ (p = 0) ”
  &&  “ (q = 0) ”
  &&  “ (8 < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : (8 < ((@Zlength Z) (l)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : (8 < ((@Zlength Z) (l)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )
.

Definition merge_sort3_entail_wit_4 :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z)) (pv': Z) (qv': Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (q = 0)) (PreH3 : (p = 0)) (PreH4 : (p = 0)) (PreH5 : (q = 0)) (PreH6 : (8 < ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll pv' s1 )
  **  (sll qv' s2 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  (sll pv' l1 )
  **  (sll qv' l2 )
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (q = 0)) (PreH3 : (p = 0)) (PreH4 : (p = 0)) (PreH5 : (q = 0)) (PreH6 : (8 < ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (s1: (@list Z)) (s2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit (@list Z))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X )) (PreH2 : (q = 0)) (PreH3 : (p = 0)) (PreH4 : (p = 0)) (PreH5 : (q = 0)) (PreH6 : (8 < ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X )
.

Definition merge_sort3_entail_wit_5 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (q: Z) (retval: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )),
  (sll retval l0 )
  **  (sll q l2 )
|--
  EX (l1: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  (sll retval l1 )
  **  (sll q l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_5_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l0)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X )
.

Definition merge_sort3_entail_wit_6 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (p: Z) (retval: Z) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )),
  (sll retval l0 )
  **  (sll p l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1_2) (l2)) X ) ”
  &&  (sll p l1_2 )
  **  (sll retval l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X ) ”
  &&  emp
).

Definition merge_sort3_entail_wit_6_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l0)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l0)) X )
.

Definition merge_sort3_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (s3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )),
  (sll retval s3 )
|--
  EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )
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

Definition merge_sort3_partial_solve_wit_3_pure :=
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : (8 < ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
) \/
(
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : (8 < ((@Zlength Z) (l)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
).

Definition merge_sort3_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (q = 0)) (PreH2 : (p = 0)) (PreH3 : (p = 0)) (PreH4 : (q = 0)) (PreH5 : (8 < ((@Zlength Z) (l)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
.

Definition merge_sort3_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z)  (PreH1 : (p = 0)) (PreH2 : (q = 0)) (PreH3 : (8 < ((@Zlength Z) (l)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X )),
  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
  **  (sll x l )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rec_rel (l) ((@nil Z)) ((@nil Z)))) (gmergesortrec_loc0)) X ) ”
  &&  “ (q = 0) ”
  &&  “ (p = 0) ”
  &&  “ (p = 0) ”
  &&  “ (q = 0) ”
  &&  “ (8 < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) (@list Z)) ((split_rel (l))) (gmergesortrec_loc0)) X ) ”
  &&  (sll x l )
  **  (sll p (@nil Z) )
  **  (sll q (@nil Z) )
.

Definition merge_sort3_partial_solve_wit_3 := merge_sort3_partial_solve_wit_3_pure -> merge_sort3_partial_solve_wit_3_aux.

Definition merge_sort3_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  (sll p l1 )
  **  (sll q l2 )
.

Definition merge_sort3_partial_solve_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  (sll q l2 )
  **  (sll p l1 )
.

Definition merge_sort3_partial_solve_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X )),
  (sll p l1 )
  **  (sll q l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l2)) X ) ”
  &&  (sll p l1 )
  **  (sll q l2 )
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
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

Definition split_rec_low_level_spec_aux : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

Definition split_rec_high_level_spec : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

Definition split_rec_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 ))
|--
EX (l_2: (@list Z)) (l1_2: (@list Z)) (l2_2: (@list Z)) (X_2: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv_2: Z) (qv_2: Z) ,
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X_2 ) ”
  &&  ((p) # Ptr  |-> pv_2)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll x l_2 )
  **  (sll pv_2 l1_2 )
  **  (sll qv_2 l2_2 ))
  **
  (  (EX (s1_2: (@list Z))  (s2_2: (@list Z))  (pv'_2: Z)  (qv'_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X_2 ) ”
  &&  ((p) # Ptr  |-> pv'_2)
  **  ((q) # Ptr  |-> qv'_2)
  **  (sll pv'_2 s1_2 )
  **  (sll qv'_2 s2_2 ))
  -*
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
.

Definition split_rec_low_level_spec_entail_high_level_spec :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z) ,
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) ))
|--
EX (l_2: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (X_2: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv_2: Z) (qv_2: Z) ,
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1) (l2)) X_2 ) ”
  &&  ((p) # Ptr  |-> pv_2)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll x l_2 )
  **  (sll pv_2 l1 )
  **  (sll qv_2 l2 ))
  **
  (  (EX (s1_2: (@list Z))  (s2_2: (@list Z))  (pv'_2: Z)  (qv'_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1_2) (s2_2)))) X_2 ) ”
  &&  ((p) # Ptr  |-> pv'_2)
  **  ((q) # Ptr  |-> qv'_2)
  **  (sll pv'_2 s1_2 )
  **  (sll qv'_2 s2_2 ))
  -*
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_merge_safety_wit_1 : merge_safety_wit_1.
Axiom proof_of_merge_safety_wit_2 : merge_safety_wit_2.
Axiom proof_of_merge_safety_wit_3 : merge_safety_wit_3.
Axiom proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Axiom proof_of_merge_entail_wit_2 : merge_entail_wit_2.
Axiom proof_of_merge_entail_wit_3_1 : merge_entail_wit_3_1.
Axiom proof_of_merge_entail_wit_3_2 : merge_entail_wit_3_2.
Axiom proof_of_merge_entail_wit_4_1 : merge_entail_wit_4_1.
Axiom proof_of_merge_entail_wit_4_2 : merge_entail_wit_4_2.
Axiom proof_of_merge_return_wit_1 : merge_return_wit_1.
Axiom proof_of_split_rec_safety_wit_1 : split_rec_safety_wit_1.
Axiom proof_of_split_rec_entail_wit_1 : split_rec_entail_wit_1.
Axiom proof_of_split_rec_entail_wit_2 : split_rec_entail_wit_2.
Axiom proof_of_split_rec_return_wit_1 : split_rec_return_wit_1.
Axiom proof_of_split_rec_return_wit_2 : split_rec_return_wit_2.
Axiom proof_of_split_rec_partial_solve_wit_1 : split_rec_partial_solve_wit_1.
Axiom proof_of_merge_sort_safety_wit_1 : merge_sort_safety_wit_1.
Axiom proof_of_merge_sort_safety_wit_2 : merge_sort_safety_wit_2.
Axiom proof_of_merge_sort_safety_wit_3 : merge_sort_safety_wit_3.
Axiom proof_of_merge_sort_entail_wit_1 : merge_sort_entail_wit_1.
Axiom proof_of_merge_sort_entail_wit_2 : merge_sort_entail_wit_2.
Axiom proof_of_merge_sort_entail_wit_3 : merge_sort_entail_wit_3.
Axiom proof_of_merge_sort_entail_wit_4 : merge_sort_entail_wit_4.
Axiom proof_of_merge_sort_entail_wit_5 : merge_sort_entail_wit_5.
Axiom proof_of_merge_sort_entail_wit_6 : merge_sort_entail_wit_6.
Axiom proof_of_merge_sort_return_wit_1 : merge_sort_return_wit_1.
Axiom proof_of_merge_sort_return_wit_2 : merge_sort_return_wit_2.
Axiom proof_of_merge_sort_partial_solve_wit_1_pure : merge_sort_partial_solve_wit_1_pure.
Axiom proof_of_merge_sort_partial_solve_wit_1 : merge_sort_partial_solve_wit_1.
Axiom proof_of_merge_sort_partial_solve_wit_2 : merge_sort_partial_solve_wit_2.
Axiom proof_of_merge_sort_partial_solve_wit_3 : merge_sort_partial_solve_wit_3.
Axiom proof_of_merge_sort_partial_solve_wit_4 : merge_sort_partial_solve_wit_4.
Axiom proof_of_merge_sort3_safety_wit_1 : merge_sort3_safety_wit_1.
Axiom proof_of_merge_sort3_safety_wit_2 : merge_sort3_safety_wit_2.
Axiom proof_of_merge_sort3_safety_wit_3 : merge_sort3_safety_wit_3.
Axiom proof_of_merge_sort3_entail_wit_1 : merge_sort3_entail_wit_1.
Axiom proof_of_merge_sort3_entail_wit_2 : merge_sort3_entail_wit_2.
Axiom proof_of_merge_sort3_entail_wit_3 : merge_sort3_entail_wit_3.
Axiom proof_of_merge_sort3_entail_wit_4 : merge_sort3_entail_wit_4.
Axiom proof_of_merge_sort3_entail_wit_5 : merge_sort3_entail_wit_5.
Axiom proof_of_merge_sort3_entail_wit_6 : merge_sort3_entail_wit_6.
Axiom proof_of_merge_sort3_return_wit_1 : merge_sort3_return_wit_1.
Axiom proof_of_merge_sort3_return_wit_2 : merge_sort3_return_wit_2.
Axiom proof_of_merge_sort3_partial_solve_wit_1 : merge_sort3_partial_solve_wit_1.
Axiom proof_of_merge_sort3_partial_solve_wit_2 : merge_sort3_partial_solve_wit_2.
Axiom proof_of_merge_sort3_partial_solve_wit_3_pure : merge_sort3_partial_solve_wit_3_pure.
Axiom proof_of_merge_sort3_partial_solve_wit_3 : merge_sort3_partial_solve_wit_3.
Axiom proof_of_merge_sort3_partial_solve_wit_4 : merge_sort3_partial_solve_wit_4.
Axiom proof_of_merge_sort3_partial_solve_wit_5 : merge_sort3_partial_solve_wit_5.
Axiom proof_of_merge_sort3_partial_solve_wit_6 : merge_sort3_partial_solve_wit_6.
Axiom proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : merge_sort3_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort3_low_level_spec_entail_high_level_spec : merge_sort3_low_level_spec_entail_high_level_spec.
Axiom proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : merge_sort2_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort2_low_level_spec_entail_high_level_spec : merge_sort2_low_level_spec_entail_high_level_spec.
Axiom proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : merge_sort_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_merge_sort_low_level_spec_entail_high_level_spec : merge_sort_low_level_spec_entail_high_level_spec.
Axiom proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : split_rec_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_split_rec_low_level_spec_entail_high_level_spec : split_rec_low_level_spec_entail_high_level_spec.

End VC_Correct.
