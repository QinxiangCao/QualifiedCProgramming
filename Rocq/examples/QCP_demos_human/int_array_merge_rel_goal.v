From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.int_array_merge_rel_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module mergeSort.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (l0: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l0))) (c)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) l0 )
  **  (IntArray.seg ret l (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l1)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) l2 )
  **  (IntArray.seg ret l (r + 1 ) l1 )))
  F.
End mergeSort.
Module merge.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (s2: (@list Z)),
ALL (l0: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as p), ((_ as q), ((_ as r), (_ as ret))))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p (q + 1 ) s1 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret p (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as p), ((_ as q), ((_ as r), (_ as ret))))) (_ : unit) =>
  (EX (s3: (@list Z))  (l1: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (IntArray.seg arr p (r + 1 ) l1 )
  **  (IntArray.seg ret p (r + 1 ) s3 )))
  F.
End merge.
End Specs.

Module FnPtrSpec.
Module mergeSort.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mergeSort" ) ) Specs.mergeSort.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "mergeSort" ) ) Specs.mergeSort.low_level_spec_aux.
End mergeSort.
Module merge.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End merge.
End FnPtrSpec.

(*----- Function merge -----*)

Definition merge_safety_wit_1 :=
forall (s1: (@list Z)) (s2: (@list Z)) (l0: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> p)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr p (q + 1 ) s1 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret p (r + 1 ) l0 )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition merge_safety_wit_2 :=
forall (s1: (@list Z)) (s2: (@list Z)) (l0: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> p)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr p (q + 1 ) s1 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret p (r + 1 ) l0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (p <= i)) (PreH3 : ((q + 1 ) <= j)) (PreH4 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH5 : (0 <= p)) (PreH6 : (p <= q)) (PreH7 : (q < r)) (PreH8 : ((r + 1 ) <= INT_MAX)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition merge_safety_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (p <= i)) (PreH3 : ((q + 1 ) <= j)) (PreH4 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH5 : (0 <= p)) (PreH6 : (p <= q)) (PreH7 : (q < r)) (PreH8 : ((r + 1 ) <= INT_MAX)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (p <= i)) (PreH4 : ((q + 1 ) <= j)) (PreH5 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH6 : (0 <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1 ) <= INT_MAX)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition merge_safety_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (p <= i)) (PreH4 : ((q + 1 ) <= j)) (PreH5 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH6 : (0 <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1 ) <= INT_MAX)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_7 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition merge_safety_wit_8 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_9 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition merge_safety_wit_10 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_11 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_safety_wit_12 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_13 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_safety_wit_14 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_15 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (j = (r + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition merge_safety_wit_16 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (i = (q + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition merge_safety_wit_17 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (i = (q + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_18 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (j = (r + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_19 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ False ”
.

Definition merge_safety_wit_20 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition merge_safety_wit_21 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_22 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_safety_wit_23 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_24 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (i = (q + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition merge_safety_wit_25 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1 ) <= j)) (PreH8 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH9 : (i = (q + 1 ))),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_26 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition merge_safety_wit_27 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_safety_wit_28 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_safety_wit_29 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_entail_wit_1 :=
(
forall (s1: (@list Z)) (s2: (@list Z)) (l0: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr p (q + 1 ) s1 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret p (r + 1 ) l0 )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (l3: (@list Z))  (l4: (@list Z))  (l5: (@list Z))  (l6: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= p) ”
  &&  “ ((q + 1 ) <= (q + 1 )) ”
  &&  “ (p = ((p + (p - p ) ) + ((q + 1 ) - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p p l4 )
  **  (IntArray.seg arr p (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) (q + 1 ) l5 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret p p l3 )
  **  (IntArray.seg ret p (r + 1 ) l6 )
) \/
(
forall (s1: (@list Z)) (s2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (r: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (s1) (s2) ((@nil Z))) X ) ”
  &&  emp
).

Definition merge_entail_wit_1_split_goal_1 :=
forall (s1: (@list Z)) (s2: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (r: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (s1) (s2) ((@nil Z))) X )
.

Definition merge_entail_wit_2_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ ((k + 1 ) = ((p + ((i + 1 ) - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p (i + 1 ) l4_2 )
  **  (IntArray.seg arr (i + 1 ) (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l1_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2) (l3_2)) X ) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ ((k + 1 ) = ((p + ((i + 1 ) - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p (i + 1 ) l4_2 )
  **  (IntArray.seg arr (i + 1 ) (q + 1 ) l1_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
).

Definition merge_entail_wit_2_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= (j + 1 )) ”
  &&  “ ((k + 1 ) = ((p + (i - p ) ) + ((j + 1 ) - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr i (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) (j + 1 ) l5_2 )
  **  (IntArray.seg arr (j + 1 ) (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2_2) (l3_2)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= (j + 1 )) ”
  &&  “ ((k + 1 ) = ((p + (i - p ) ) + ((j + 1 ) - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr (q + 1 ) (j + 1 ) l5_2 )
  **  (IntArray.seg arr (j + 1 ) (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
).

Definition merge_entail_wit_3_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (p <= i)) (PreH4 : ((q + 1 ) <= j)) (PreH5 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH6 : (0 <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  (EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr i (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p k l3_2 )
  **  (IntArray.seg ret k (r + 1 ) l6_2 ))
  ||
  (EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (j = (r + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr i (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p k l3_2 )
  **  (IntArray.seg ret k (r + 1 ) l6_2 ))
.

Definition merge_entail_wit_3_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= (r + 1 ))) (PreH2 : (i < (q + 1 ))) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH4 : (p <= i)) (PreH5 : ((q + 1 ) <= j)) (PreH6 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH7 : (0 <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (j = (r + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr i (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p k l3_2 )
  **  (IntArray.seg ret k (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= (r + 1 ))) (PreH2 : (i < (q + 1 ))) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH4 : (p <= i)) (PreH5 : ((q + 1 ) <= j)) (PreH6 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH7 : (0 <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1 ) <= INT_MAX)),
  TT && emp 
|--
  “ (j = (r + 1 )) ”
  &&  emp
).

Definition merge_entail_wit_3_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= (r + 1 ))) (PreH2 : (i < (q + 1 ))) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH4 : (p <= i)) (PreH5 : ((q + 1 ) <= j)) (PreH6 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH7 : (0 <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1 ) <= INT_MAX)),
  (j = (r + 1 ))
.

Definition merge_entail_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (i - i ) l1 0)) (l6)) )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
|--
  (EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ ((k + 1 ) = ((p + ((i + 1 ) - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ ((i + 1 ) = (q + 1 )) ”
  &&  (IntArray.seg arr p (i + 1 ) l4_2 )
  **  (IntArray.seg arr (i + 1 ) (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 ))
  ||
  (EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ ((k + 1 ) = ((p + ((i + 1 ) - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (j = (r + 1 )) ”
  &&  (IntArray.seg arr p (i + 1 ) l4_2 )
  **  (IntArray.seg arr (i + 1 ) (q + 1 ) l1_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 ))
.

Definition merge_entail_wit_5_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p k l3_2 )
  **  (IntArray.seg ret k (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
  &&  emp
).

Definition merge_entail_wit_5_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
.

Definition merge_entail_wit_5_1_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  TT && emp 
.

Definition merge_entail_wit_5_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr (q + 1 ) j l5_2 )
  **  (IntArray.seg arr j (r + 1 ) l2_2 )
  **  (IntArray.seg ret p k l3_2 )
  **  (IntArray.seg ret k (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  “ (i = (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
  &&  emp
).

Definition merge_entail_wit_5_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  “ (i = (q + 1 )) ”
.

Definition merge_entail_wit_5_2_split_goal_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
.

Definition merge_entail_wit_5_2_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
|--
  TT && emp 
.

Definition merge_entail_wit_6 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= (j + 1 )) ”
  &&  “ ((k + 1 ) = ((p + (i - p ) ) + ((j + 1 ) - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (IntArray.seg arr p i l4_2 )
  **  (IntArray.seg arr (q + 1 ) (j + 1 ) l5_2 )
  **  (IntArray.seg arr (j + 1 ) (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg ret k (r + 1 ) ((@replace_Znth Z) ((k - k )) ((Znth (j - j ) l2 0)) (l6)) )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l5_2: (@list Z))  (l6_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2_2) (l3_2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= (j + 1 )) ”
  &&  “ ((k + 1 ) = ((p + (i - p ) ) + ((j + 1 ) - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (IntArray.seg arr (q + 1 ) (j + 1 ) l5_2 )
  **  (IntArray.seg arr (j + 1 ) (r + 1 ) l2_2 )
  **  (IntArray.seg ret p (k + 1 ) l3_2 )
  **  (IntArray.seg ret (k + 1 ) (r + 1 ) l6_2 )
).

Definition merge_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  EX (s3: (@list Z))  (l1: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (IntArray.seg arr p (r + 1 ) l1 )
  **  (IntArray.seg ret p (r + 1 ) s3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  EX (s3: (@list Z))  (l1: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (IntArray.seg arr p (r + 1 ) l1 )
  **  (IntArray.seg ret p (r + 1 ) s3 )
).

Definition merge_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : (i < (q + 1 ))) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH4 : (p <= i)) (PreH5 : ((q + 1 ) <= j)) (PreH6 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH7 : (0 <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) l1 0))
  **  (IntArray.missing_i arr i i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : (i < (q + 1 ))) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH4 : (p <= i)) (PreH5 : ((q + 1 ) <= j)) (PreH6 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH7 : (0 <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth (j - j ) l2 0))
  **  (IntArray.missing_i arr j j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0)) ”
  &&  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) l1 0))
  **  (IntArray.missing_i arr i i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((Znth (i - i ) l1 0) <= (Znth (j - j ) l2 0)) ”
  &&  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((ret + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ret k k (r + 1 ) l6 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
.

Definition merge_partial_solve_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0)) ”
  &&  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth (j - j ) l2 0))
  **  (IntArray.missing_i arr j j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0))) (PreH2 : (j < (r + 1 ))) (PreH3 : (i < (q + 1 ))) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH5 : (p <= i)) (PreH6 : ((q + 1 ) <= j)) (PreH7 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH8 : (0 <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ ((Znth (i - i ) l1 0) > (Znth (j - j ) l2 0)) ”
  &&  “ (j < (r + 1 )) ”
  &&  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (((ret + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ret k k (r + 1 ) l6 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
.

Definition merge_partial_solve_wit_7 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (j = (r + 1 )) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) l1 0))
  **  (IntArray.missing_i arr i i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_8 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < (q + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (j = (r + 1 ))),
  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (i < (q + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel (l1) (l2) (l3)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (j = (r + 1 )) ”
  &&  (((ret + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ret k k (r + 1 ) l6 )
  **  (IntArray.seg arr i (q + 1 ) l1 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
.

Definition merge_partial_solve_wit_9 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (j < (r + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth (j - j ) l2 0))
  **  (IntArray.missing_i arr j j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
.

Definition merge_partial_solve_wit_10 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (p: Z) (q: Z) (r: Z) (ret: Z) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (l6: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < (r + 1 ))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X )) (PreH3 : (0 <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1 ) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1 ) <= j)) (PreH9 : (k = ((p + (i - p ) ) + (j - (q + 1 ) ) ))) (PreH10 : (i = (q + 1 ))),
  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
  **  (IntArray.seg ret k (r + 1 ) l6 )
|--
  “ (j < (r + 1 )) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_from_mid_rel ((@nil Z)) (l2) (l3)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (p <= i) ”
  &&  “ ((q + 1 ) <= j) ”
  &&  “ (k = ((p + (i - p ) ) + (j - (q + 1 ) ) )) ”
  &&  “ (i = (q + 1 )) ”
  &&  (((ret + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ret k k (r + 1 ) l6 )
  **  (IntArray.seg arr j (r + 1 ) l2 )
  **  (IntArray.seg arr p i l4 )
  **  (IntArray.seg arr (q + 1 ) j l5 )
  **  (IntArray.seg ret p k l3 )
.

(*----- Function mergeSort -----*)

Definition mergeSort_safety_wit_1 :=
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ ((l + ((r - l ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + ((r - l ) ÷ 2 ) )) ”
) \/
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ ((l + ((r - l ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + ((r - l ) ÷ 2 ) )) ”
).

Definition mergeSort_safety_wit_1_split_goal_1 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ ((l + ((r - l ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition mergeSort_safety_wit_1_split_goal_2 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ ((INT_MIN) <= (l + ((r - l ) ÷ 2 ) )) ”
.

Definition mergeSort_safety_wit_2 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ (((r - l ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition mergeSort_safety_wit_3 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ ((r - l ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - l )) ”
.

Definition mergeSort_safety_wit_4 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mergeSort_safety_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg ret l (m + 1 ) l3 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition mergeSort_safety_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  (IntArray.seg ret l (m + 1 ) l3 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergeSort_entail_wit_1 :=
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= (l + ((r - l ) ÷ 2 ) )) ”
  &&  “ ((l + ((r - l ) ÷ 2 ) ) < r) ”
  &&  (IntArray.seg arr l ((l + ((r - l ) ÷ 2 ) ) + 1 ) l1 )
  **  (IntArray.seg arr ((l + ((r - l ) ÷ 2 ) ) + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret l ((l + ((r - l ) ÷ 2 ) ) + 1 ) l1 )
  **  (IntArray.seg ret ((l + ((r - l ) ÷ 2 ) ) + 1 ) (r + 1 ) l2 )
) \/
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l < r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= (l + ((r - l ) ÷ 2 ) )) ”
  &&  “ ((l + ((r - l ) ÷ 2 ) ) < r) ”
  &&  (IntArray.seg arr l ((l + ((r - l ) ÷ 2 ) ) + 1 ) l1 )
  **  (IntArray.seg arr ((l + ((r - l ) ÷ 2 ) ) + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret l ((l + ((r - l ) ÷ 2 ) ) + 1 ) l1 )
  **  (IntArray.seg ret ((l + ((r - l ) ÷ 2 ) ) + 1 ) (r + 1 ) l2 )
).

Definition mergeSort_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (l2: (@list Z)) (m: Z) (l1: (@list Z)) (l2_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l1)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg ret l (m + 1 ) l2_2 )
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
|--
  EX (l1_2: (@list Z))  (l2_3: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2_3))) ((mergesortrec_loc2 (l1_2)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  (IntArray.seg arr l (m + 1 ) l1_2 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2_3 )
  **  (IntArray.seg ret l (m + 1 ) l3 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2_3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z) (l2: (@list Z)) (m: Z) (l1: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l1)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  emp
).

Definition mergeSort_entail_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z) (l2: (@list Z)) (m: Z) (l1: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((gmergesortrec_loc1 (l2))) (l1)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )
.

Definition mergeSort_entail_wit_3 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (l1: (@list Z)) (l3: (@list Z)) (l1_2: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l1_2)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l1_2 )
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg ret l (m + 1 ) l3 )
|--
  EX (s1: (@list Z))  (s2: (@list Z))  (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  (IntArray.seg arr l (m + 1 ) s1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret l (r + 1 ) l0 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z) (m: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l1_2)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l1_2)) X ) ”
  &&  emp
).

Definition mergeSort_entail_wit_3_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z) (m: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit (@list Z))) ((mergesortrec_loc2 (l1))) (l1_2)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (l1) (l1_2)) X )
.

Definition mergeSort_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (s3: (@list Z)) (l1: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg arr l (r + 1 ) l1 )
  **  (IntArray.seg ret l (r + 1 ) s3 )
|--
  EX (s2: (@list Z))  (s3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3_2 )
  **  (IntArray.seg ret l (r + 1 ) s2 )
.

Definition mergeSort_return_wit_2 :=
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z)  (PreH1 : (l >= r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )
|--
  EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 )
) \/
(
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z)  (PreH1 : (l >= r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X ) ”
  &&  emp
).

Definition mergeSort_return_wit_2_split_goal_1 :=
forall (s1: (@list Z)) (X: ((@list Z) -> (unit -> Prop))) (l: Z) (r: Z)  (PreH1 : (l >= r)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X )) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1 ) <= INT_MAX)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s1)) X )
.

Definition mergeSort_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (l1: (@list Z)) (l2: (@list Z)) (m: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret l (m + 1 ) l1 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= m) ”
  &&  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  (IntArray.seg ret l (m + 1 ) l1 )
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
.

Definition mergeSort_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg ret l (m + 1 ) l3 )
  **  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (0 <= (m + 1 )) ”
  &&  “ ((m + 1 ) <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) (@list Z)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  (IntArray.seg ret (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) l2 )
  **  (IntArray.seg arr l (m + 1 ) l1 )
  **  (IntArray.seg ret l (m + 1 ) l3 )
.

Definition mergeSort_partial_solve_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) (m: Z) (s1: (@list Z)) (s2: (@list Z)) (l0: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X )) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1 ) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)),
  (IntArray.seg arr l (m + 1 ) s1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret l (r + 1 ) l0 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ (l < r) ”
  &&  “ (l <= m) ”
  &&  “ (m < r) ”
  &&  (IntArray.seg arr l (m + 1 ) s1 )
  **  (IntArray.seg arr (m + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret l (r + 1 ) l0 )
.

(* Shallow FunAssertion specs for mergeSort. *)
Definition mergeSort_sig : FuncSig := ([ * i32; i32; i32;  * i32], void)%ctype.

Definition mergeSort_low_level_spec : naive_C_Rules.Spec mergeSort_sig :=
  fun F =>
ALL (s1: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 )))
  F.

Definition mergeSort_low_level_spec_aux : naive_C_Rules.Spec mergeSort_sig :=
  fun F =>
ALL B : Type,
ALL (l0: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l0))) (c)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) l0 )
  **  (IntArray.seg ret l (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l1)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) l2 )
  **  (IntArray.seg ret l (r + 1 ) l1 )))
  F.

Definition mergeSort_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (l0: (@list Z)) (c: ((@list Z) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (arr: Z) (l: Z) (r: Z) (ret: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l0))) (c)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) l0 )
  **  (IntArray.seg ret l (r + 1 ) l0 ))
|--
EX (s1: (@list Z)) (X_2: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 ))
  **
  (  (EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X_2 ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 ))
  -*
  (EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l1)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) l2 )
  **  (IntArray.seg ret l (r + 1 ) l1 )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_merge_safety_wit_1 : merge_safety_wit_1.
Axiom proof_of_merge_safety_wit_2 : merge_safety_wit_2.
Axiom proof_of_merge_safety_wit_3 : merge_safety_wit_3.
Axiom proof_of_merge_safety_wit_4 : merge_safety_wit_4.
Axiom proof_of_merge_safety_wit_5 : merge_safety_wit_5.
Axiom proof_of_merge_safety_wit_6 : merge_safety_wit_6.
Axiom proof_of_merge_safety_wit_7 : merge_safety_wit_7.
Axiom proof_of_merge_safety_wit_8 : merge_safety_wit_8.
Axiom proof_of_merge_safety_wit_9 : merge_safety_wit_9.
Axiom proof_of_merge_safety_wit_10 : merge_safety_wit_10.
Axiom proof_of_merge_safety_wit_11 : merge_safety_wit_11.
Axiom proof_of_merge_safety_wit_12 : merge_safety_wit_12.
Axiom proof_of_merge_safety_wit_13 : merge_safety_wit_13.
Axiom proof_of_merge_safety_wit_14 : merge_safety_wit_14.
Axiom proof_of_merge_safety_wit_15 : merge_safety_wit_15.
Axiom proof_of_merge_safety_wit_16 : merge_safety_wit_16.
Axiom proof_of_merge_safety_wit_17 : merge_safety_wit_17.
Axiom proof_of_merge_safety_wit_18 : merge_safety_wit_18.
Axiom proof_of_merge_safety_wit_19 : merge_safety_wit_19.
Axiom proof_of_merge_safety_wit_20 : merge_safety_wit_20.
Axiom proof_of_merge_safety_wit_21 : merge_safety_wit_21.
Axiom proof_of_merge_safety_wit_22 : merge_safety_wit_22.
Axiom proof_of_merge_safety_wit_23 : merge_safety_wit_23.
Axiom proof_of_merge_safety_wit_24 : merge_safety_wit_24.
Axiom proof_of_merge_safety_wit_25 : merge_safety_wit_25.
Axiom proof_of_merge_safety_wit_26 : merge_safety_wit_26.
Axiom proof_of_merge_safety_wit_27 : merge_safety_wit_27.
Axiom proof_of_merge_safety_wit_28 : merge_safety_wit_28.
Axiom proof_of_merge_safety_wit_29 : merge_safety_wit_29.
Axiom proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Axiom proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1.
Axiom proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2.
Axiom proof_of_merge_entail_wit_3_1 : merge_entail_wit_3_1.
Axiom proof_of_merge_entail_wit_3_2 : merge_entail_wit_3_2.
Axiom proof_of_merge_entail_wit_4 : merge_entail_wit_4.
Axiom proof_of_merge_entail_wit_5_1 : merge_entail_wit_5_1.
Axiom proof_of_merge_entail_wit_5_2 : merge_entail_wit_5_2.
Axiom proof_of_merge_entail_wit_6 : merge_entail_wit_6.
Axiom proof_of_merge_return_wit_1 : merge_return_wit_1.
Axiom proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1.
Axiom proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2.
Axiom proof_of_merge_partial_solve_wit_3 : merge_partial_solve_wit_3.
Axiom proof_of_merge_partial_solve_wit_4 : merge_partial_solve_wit_4.
Axiom proof_of_merge_partial_solve_wit_5 : merge_partial_solve_wit_5.
Axiom proof_of_merge_partial_solve_wit_6 : merge_partial_solve_wit_6.
Axiom proof_of_merge_partial_solve_wit_7 : merge_partial_solve_wit_7.
Axiom proof_of_merge_partial_solve_wit_8 : merge_partial_solve_wit_8.
Axiom proof_of_merge_partial_solve_wit_9 : merge_partial_solve_wit_9.
Axiom proof_of_merge_partial_solve_wit_10 : merge_partial_solve_wit_10.
Axiom proof_of_mergeSort_safety_wit_1 : mergeSort_safety_wit_1.
Axiom proof_of_mergeSort_safety_wit_2 : mergeSort_safety_wit_2.
Axiom proof_of_mergeSort_safety_wit_3 : mergeSort_safety_wit_3.
Axiom proof_of_mergeSort_safety_wit_4 : mergeSort_safety_wit_4.
Axiom proof_of_mergeSort_safety_wit_5 : mergeSort_safety_wit_5.
Axiom proof_of_mergeSort_safety_wit_6 : mergeSort_safety_wit_6.
Axiom proof_of_mergeSort_entail_wit_1 : mergeSort_entail_wit_1.
Axiom proof_of_mergeSort_entail_wit_2 : mergeSort_entail_wit_2.
Axiom proof_of_mergeSort_entail_wit_3 : mergeSort_entail_wit_3.
Axiom proof_of_mergeSort_return_wit_1 : mergeSort_return_wit_1.
Axiom proof_of_mergeSort_return_wit_2 : mergeSort_return_wit_2.
Axiom proof_of_mergeSort_partial_solve_wit_1 : mergeSort_partial_solve_wit_1.
Axiom proof_of_mergeSort_partial_solve_wit_2 : mergeSort_partial_solve_wit_2.
Axiom proof_of_mergeSort_partial_solve_wit_3 : mergeSort_partial_solve_wit_3.
Axiom proof_of_mergeSort_low_level_spec_entail_low_level_spec_aux : mergeSort_low_level_spec_entail_low_level_spec_aux.

End VC_Correct.
