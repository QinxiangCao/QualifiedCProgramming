From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_lib.
Local Open Scope sac.

Module Specs.
Module energyNecklace.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (beads_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as beads), (_ as n)) =>
  (“ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )))
  (fun '((_ as beads), (_ as n)) retval =>
  (“ (EnergyNecklaceAnswer beads_l n retval ) ”
  &&  (IntArray.full beads n beads_l )))
  F.
End energyNecklace.
End Specs.

Module FnPtrSpec.
Module energyNecklace.
Definition default : Assertion :=
  func_ptr_spec ( &( "energyNecklace" ) ) Specs.energyNecklace.default.
End energyNecklace.
End FnPtrSpec.

(*----- Function energyNecklace -----*)

Definition energyNecklace_safety_wit_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "total" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full beads n beads_l )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition energyNecklace_safety_wit_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "total" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full beads n beads_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition energyNecklace_safety_wit_3 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> (2 * n ))
  **  ((( &( "total" ) )) # Int  |-> (2 * n ))
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full beads n beads_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_4 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 (i + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (i + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition energyNecklace_safety_wit_5 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 (i + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (i + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_6 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) i total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_7 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((n + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + i )) ”
.

Definition energyNecklace_safety_wit_8 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 ((n + i ) + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) ((n + i ) + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition energyNecklace_safety_wit_9 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 ((n + i ) + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) ((n + i ) + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_10 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_11 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (((@Zlength Z) (beads_l)) = n)) (PreH8 : (((@Zlength Z) (dp_l)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total * width ))) (PreH11 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) i (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((total * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total * width )) ”
.

Definition energyNecklace_safety_wit_12 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) i (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_13 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) (total * width ) )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition energyNecklace_safety_wit_14 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) (total * width ) )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_15 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) i (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition energyNecklace_safety_wit_16 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_17 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left <= (total - len ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= len)) (PreH19 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH20 : (2 <= len)) (PreH21 : (0 <= left)) (PreH22 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH23 : (((@Zlength Z) (beads_l)) = n)) (PreH24 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH25 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH26 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((total - len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total - len )) ”
.

Definition energyNecklace_safety_wit_18 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((left + len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + len ) - 1 )) ”
.

Definition energyNecklace_safety_wit_19 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((left + len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + len )) ”
.

Definition energyNecklace_safety_wit_20 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_21 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_22 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "left_value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((left * width ) + split ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left * width ) + split )) ”
.

Definition energyNecklace_safety_wit_23 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "left_value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((left * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * width )) ”
.

Definition energyNecklace_safety_wit_24 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((split + 1 ) * width ) + right ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((split + 1 ) * width ) + right )) ”
.

Definition energyNecklace_safety_wit_25 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((split + 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((split + 1 ) * width )) ”
.

Definition energyNecklace_safety_wit_26 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition energyNecklace_safety_wit_27 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_28 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) )) ”
) \/
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) )) ”
).

Definition energyNecklace_safety_wit_28_split_goal_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) <= INT_MAX) ”
.

Definition energyNecklace_safety_wit_28_split_goal_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((INT_MIN) <= (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) )) ”
.

Definition energyNecklace_safety_wit_29 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((right + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right + 1 )) ”
.

Definition energyNecklace_safety_wit_30 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) )) ”
) \/
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) )) ”
).

Definition energyNecklace_safety_wit_30_split_goal_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) <= INT_MAX) ”
.

Definition energyNecklace_safety_wit_30_split_goal_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((INT_MIN) <= ((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) )) ”
.

Definition energyNecklace_safety_wit_31 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition energyNecklace_safety_wit_32 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_33 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_34 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) )) ”
) \/
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) )) ”
).

Definition energyNecklace_safety_wit_34_split_goal_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) ) <= INT_MAX) ”
.

Definition energyNecklace_safety_wit_34_split_goal_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((INT_MIN) <= (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) )) ”
.

Definition energyNecklace_safety_wit_35 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) )) ”
) \/
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) )) ”
).

Definition energyNecklace_safety_wit_35_split_goal_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) <= INT_MAX) ”
.

Definition energyNecklace_safety_wit_35_split_goal_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  ((( &( "left_value" ) )) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((INT_MIN) <= ((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) )) ”
.

Definition energyNecklace_safety_wit_36 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1 ) < total)) (PreH15 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH16 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH17 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH18 : (candidate = ((left_value + right_value ) + gain ))) (PreH19 : (0 <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Z) (beads_l)) = n)) (PreH24 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n )) (PreH26 : (0 <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Z) (vals_l)) = total)) (PreH29 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH32 : (2 <= len)) (PreH33 : (0 <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH35 : ((left + len ) <= total)) (PreH36 : (left <= (split + 1 ))) (PreH37 : ((split + 1 ) <= ((left + len ) - 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1 ) best )) (PreH41 : (((@Zlength Z) (beads_l)) = n)) (PreH42 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH43 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH44 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition energyNecklace_safety_wit_37 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1 ) < total)) (PreH15 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH16 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH17 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH18 : (candidate = ((left_value + right_value ) + gain ))) (PreH19 : (0 <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Z) (beads_l)) = n)) (PreH24 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n )) (PreH26 : (0 <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Z) (vals_l)) = total)) (PreH29 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH32 : (2 <= len)) (PreH33 : (0 <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH35 : ((left + len ) <= total)) (PreH36 : (left <= (split + 1 ))) (PreH37 : ((split + 1 ) <= ((left + len ) - 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1 ) best )) (PreH41 : (((@Zlength Z) (beads_l)) = n)) (PreH42 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH43 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH44 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_38 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((left * width ) + right ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left * width ) + right )) ”
.

Definition energyNecklace_safety_wit_39 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((left * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * width )) ”
.

Definition energyNecklace_safety_wit_40 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) ((@replace_Znth Z) (((left * width ) + right )) (best) (dp_l)) )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition energyNecklace_safety_wit_41 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) ((@replace_Znth Z) (((left * width ) + right )) (best) (dp_l)) )
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_42 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left >= (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition energyNecklace_safety_wit_43 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left >= (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_44 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_45 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition energyNecklace_safety_wit_46 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((((start * width ) + start ) + n ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((start * width ) + start ) + n ) - 1 )) ”
.

Definition energyNecklace_safety_wit_47 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((((start * width ) + start ) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((start * width ) + start ) + n )) ”
.

Definition energyNecklace_safety_wit_48 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (((start * width ) + start ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((start * width ) + start )) ”
.

Definition energyNecklace_safety_wit_49 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((start * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start * width )) ”
.

Definition energyNecklace_safety_wit_50 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_safety_wit_51 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH10 : (0 <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n )) (PreH17 : (0 <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Z) (vals_l)) = total)) (PreH20 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH21 : (1 <= (n + 1 ))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH23 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH24 : (EnergyValsDuplicated beads_l vals_l n )) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (width = total)) (PreH27 : (0 <= (start + 1 ))) (PreH28 : ((start + 1 ) <= n)) (PreH29 : (0 <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1 ) answer )) (PreH32 : (((@Zlength Z) (beads_l)) = n)) (PreH33 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH34 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH35 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition energyNecklace_safety_wit_52 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH10 : (0 <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n )) (PreH17 : (0 <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Z) (vals_l)) = total)) (PreH20 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH21 : (1 <= (n + 1 ))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH23 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH24 : (EnergyValsDuplicated beads_l vals_l n )) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (width = total)) (PreH27 : (0 <= (start + 1 ))) (PreH28 : ((start + 1 ) <= n)) (PreH29 : (0 <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1 ) answer )) (PreH32 : (((@Zlength Z) (beads_l)) = n)) (PreH33 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH34 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH35 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "beads" ) )) # Ptr  |-> beads)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition energyNecklace_entail_wit_1 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  (IntArray.full beads n beads_l )
|--
  EX (vals_l: (@list Z)) ,
  “ ((2 * n ) = (2 * n )) ”
  &&  “ ((2 * n ) = (2 * n )) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= (2 * n )) ”
  &&  “ ((2 * n ) <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l)) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (0) (vals_l)) ((@sublist Z) (0) (0) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 0 vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) 0 (2 * n ) )
  **  (IntArray.undef_full ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
|--
  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (0) ((@nil Z))) ((@sublist Z) (0) (0) (beads_l)) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (IntArray.undef_seg ( &( "vals" ) ) 0 (2 * n ) )
  **  (IntArray.undef_full ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
).

Definition energyNecklace_entail_wit_1_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
|--
  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (0) ((@nil Z))) ((@sublist Z) (0) (0) (beads_l)) ) ”
.

Definition energyNecklace_entail_wit_1_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition energyNecklace_entail_wit_1_split_goal_spatial :=
forall (beads_l: (@list Z)) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (beads_l)) = n)) (PreH4 : (((@Zlength Z) (beads_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH7 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
|--
  (IntArray.undef_seg ( &( "vals" ) ) 0 (2 * n ) )
  **  (IntArray.undef_full ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_entail_wit_2 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 (i + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (i + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = (i + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) ((i + 1 )) (vals_l_2)) ((@sublist Z) (0) ((i + 1 )) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (i + 1 ) vals_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (i + 1 ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) ((i + 1 )) (((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))))) ((@sublist Z) (0) ((i + 1 )) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_2_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) ((i + 1 )) (((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))))) ((@sublist Z) (0) ((i + 1 )) (beads_l)) )
.

Definition energyNecklace_entail_wit_2_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) (((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition energyNecklace_entail_wit_3 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) i total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = (n + 0 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l_2)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + 0 )) (vals_l_2)) ((@sublist Z) (0) (0) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + 0 ) vals_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + 0 ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
|--
  EX (vals_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = (n + 0 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l_2)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + 0 )) (vals_l_2)) ((@sublist Z) (0) (0) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.seg ( &( "vals" ) ) 0 (n + 0 ) vals_l_2 )
).

Definition energyNecklace_entail_wit_4 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 ((n + i ) + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "vals" ) ) ((n + i ) + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = (n + (i + 1 ) )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l_2)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + (i + 1 ) )) (vals_l_2)) ((@sublist Z) (0) ((i + 1 )) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + (i + 1 ) ) vals_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + (i + 1 ) ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "vals" ) ) 0 ((n + i ) + 1 ) ((@app Z) (vals_l) (((@cons Z) ((Znth i beads_l 0)) ((@nil Z))))) )
|--
  EX (vals_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = (n + (i + 1 ) )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l_2)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + (i + 1 ) )) (vals_l_2)) ((@sublist Z) (0) ((i + 1 )) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.seg ( &( "vals" ) ) 0 (n + (i + 1 ) ) vals_l_2 )
).

Definition energyNecklace_entail_wit_5 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (total * width )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.seg ( &( "dp" ) ) 0 0 dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) 0 (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition energyNecklace_entail_wit_5_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyValsDuplicated beads_l vals_l n )
.

Definition energyNecklace_entail_wit_5_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((@Forall Z) ((@eq Z) (0)) (@nil Z) )
.

Definition energyNecklace_entail_wit_5_split_goal_3 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition energyNecklace_entail_wit_6 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) (total * width ) )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (i + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (total * width )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (0)) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_6_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((@Forall Z) ((@eq Z) (0)) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
.

Definition energyNecklace_entail_wit_6_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) (((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition energyNecklace_entail_wit_7 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) i (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= 2) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width 2 ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyLengthsComplete vals_l dp_l total 2 ) ”
  &&  “ (((@Zlength Z) (vals_l)) = (2 * n )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_7_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLengthsComplete vals_l dp_l total 2 )
.

Definition energyNecklace_entail_wit_7_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i >= (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) (vals_l)) = (2 * n ))
.

Definition energyNecklace_entail_wit_8 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (total - len )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= 0) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len 0 ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyLeftComplete vals_l dp_l total len 0 ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_8_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLeftComplete vals_l dp_l total len 0 )
.

Definition energyNecklace_entail_wit_9 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (((left + len ) - 1 ) = ((left + len ) - 1 )) ”
  &&  “ (left < ((left + len ) - 1 )) ”
  &&  “ (0 <= ((left + len ) - 1 )) ”
  &&  “ (((left + len ) - 1 ) < total) ”
  &&  “ ((((left + len ) - 1 ) + 1 ) < total) ”
  &&  “ (left <= left) ”
  &&  “ (left <= ((left + len ) - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= left) ”
  &&  “ (left <= ((left + len ) - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left left 0 ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left left 0 ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_9_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left < (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergySplitBest vals_l dp_l total len left left 0 )
.

Definition energyNecklace_entail_wit_10 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ ((((split + 1 ) * total ) + ((left + len ) - 1 ) ) < ((2 * n ) * total )) ”
  &&  “ (((left * total ) + split ) < ((2 * n ) * total )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_10_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((((split + 1 ) * total ) + ((left + len ) - 1 ) ) < ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_10_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((left * total ) + split ) < ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_11 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ ((Znth ((left * width ) + split ) dp_l 0) = (Znth ((left * width ) + split ) dp_l_2 0)) ”
  &&  “ ((Znth (((split + 1 ) * width ) + right ) dp_l 0) = (Znth (((split + 1 ) * width ) + right ) dp_l_2 0)) ”
  &&  “ ((((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) = (((Znth left vals_l_2 0) * (Znth (split + 1 ) vals_l_2 0) ) * (Znth (right + 1 ) vals_l_2 0) )) ”
  &&  “ ((((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) ) = (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) )) ”
  &&  “ (0 <= (((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) )) ”
  &&  “ ((((Znth ((left * width ) + split ) dp_l 0) + (Znth (((split + 1 ) * width ) + right ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ) ) <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ ((((Znth ((left * total ) + split ) dp_l 0) + (Znth (((split + 1 ) * total ) + ((left + len ) - 1 ) ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (((left + len ) - 1 ) + 1 ) vals_l 0) ) ) <= 2100000000) ”
  &&  “ (0 <= (((Znth ((left * total ) + split ) dp_l 0) + (Znth (((split + 1 ) * total ) + ((left + len ) - 1 ) ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (((left + len ) - 1 ) + 1 ) vals_l 0) ) )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_11_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((((Znth ((left * total ) + split ) dp_l 0) + (Znth (((split + 1 ) * total ) + ((left + len ) - 1 ) ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (((left + len ) - 1 ) + 1 ) vals_l 0) ) ) <= 2100000000)
.

Definition energyNecklace_entail_wit_11_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (0 <= (((Znth ((left * total ) + split ) dp_l 0) + (Znth (((split + 1 ) * total ) + ((left + len ) - 1 ) ) dp_l 0) ) + (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (((left + len ) - 1 ) + 1 ) vals_l 0) ) ))
.

Definition energyNecklace_entail_wit_12_1 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (left_value = (Znth ((left * width ) + split ) dp_l_2 0)) ”
  &&  “ (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l_2 0)) ”
  &&  “ (gain = (((Znth left vals_l_2 0) * (Znth (split + 1 ) vals_l_2 0) ) * (Znth (right + 1 ) vals_l_2 0) )) ”
  &&  “ (candidate = ((left_value + right_value ) + gain )) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 2100000000) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= ((left + len ) - 1 )) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1 ) candidate ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left (split + 1 ) ((left_value + right_value ) + gain ) ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_12_1_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergySplitBest vals_l dp_l total len left (split + 1 ) ((left_value + right_value ) + gain ) )
.

Definition energyNecklace_entail_wit_12_2 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (left_value = (Znth ((left * width ) + split ) dp_l_2 0)) ”
  &&  “ (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l_2 0)) ”
  &&  “ (gain = (((Znth left vals_l_2 0) * (Znth (split + 1 ) vals_l_2 0) ) * (Znth (right + 1 ) vals_l_2 0) )) ”
  &&  “ (candidate = ((left_value + right_value ) + gain )) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 2100000000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1 ) best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left (split + 1 ) best ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_12_2_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : (0 <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1 ) < total)) (PreH18 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH19 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH20 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH21 : (candidate = ((left_value + right_value ) + gain ))) (PreH22 : (0 <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n )) (PreH27 : (0 <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Z) (vals_l)) = total)) (PreH30 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH33 : (2 <= len)) (PreH34 : (0 <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH36 : ((left + len ) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len ) - 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH42 : (((@Zlength Z) (beads_l)) = n)) (PreH43 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH44 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH45 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergySplitBest vals_l dp_l total len left (split + 1 ) best )
.

Definition energyNecklace_entail_wit_13 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (left_value: Z) (right_value: Z) (gain: Z) (candidate: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1 ) < total)) (PreH15 : (left_value = (Znth ((left * width ) + split ) dp_l 0))) (PreH16 : (right_value = (Znth (((split + 1 ) * width ) + right ) dp_l 0))) (PreH17 : (gain = (((Znth left vals_l 0) * (Znth (split + 1 ) vals_l 0) ) * (Znth (right + 1 ) vals_l 0) ))) (PreH18 : (candidate = ((left_value + right_value ) + gain ))) (PreH19 : (0 <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Z) (beads_l)) = n)) (PreH24 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n )) (PreH26 : (0 <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Z) (vals_l)) = total)) (PreH29 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH32 : (2 <= len)) (PreH33 : (0 <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH35 : ((left + len ) <= total)) (PreH36 : (left <= (split + 1 ))) (PreH37 : ((split + 1 ) <= ((left + len ) - 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1 ) best )) (PreH41 : (((@Zlength Z) (beads_l)) = n)) (PreH42 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH43 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH44 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= right) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1 ) best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_entail_wit_14 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + right )) ”
  &&  “ (((left * width ) + right ) < (total * width )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= right) ”
  &&  “ (right <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l_2 dp_l_2 width len left right best ) ”
  &&  “ (EnergyIntervalBest vals_l_2 left right best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyIntervalBest vals_l left ((left + len ) - 1 ) best ) ”
  &&  “ (EnergySplitBest vals_l dp_l total len left ((left + len ) - 1 ) best ) ”
  &&  “ (((left * total ) + ((left + len ) - 1 ) ) < ((2 * n ) * total )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_14_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyIntervalBest vals_l left ((left + len ) - 1 ) best )
.

Definition energyNecklace_entail_wit_14_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergySplitBest vals_l dp_l total len left ((left + len ) - 1 ) best )
.

Definition energyNecklace_entail_wit_14_split_goal_3 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < (total - len ))) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : (0 <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Z) (beads_l)) = n)) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n )) (PreH24 : (0 <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Z) (vals_l)) = total)) (PreH27 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH30 : (2 <= len)) (PreH31 : (0 <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH33 : ((left + len ) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len ) - 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH39 : (((@Zlength Z) (beads_l)) = n)) (PreH40 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH41 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH42 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((left * total ) + ((left + len ) - 1 ) ) < ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_15 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) ((@replace_Znth Z) (((left * width ) + right )) (best) (dp_l)) )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= (total - len )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len (left + 1 ) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyLeftComplete vals_l ((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)) total len (left + 1 ) ) ”
  &&  “ (EnergyLengthsComplete vals_l ((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)) total len ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)))) = ((2 * n ) * total )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)))) = ((2 * n ) * total )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_15_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLeftComplete vals_l ((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)) total len (left + 1 ) )
.

Definition energyNecklace_entail_wit_15_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLengthsComplete vals_l ((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)) total len )
.

Definition energyNecklace_entail_wit_15_split_goal_3 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) (((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)))) = ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_15_split_goal_4 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((@Zlength Z) (((@replace_Znth Z) (((left * total ) + ((left + len ) - 1 ) )) (best) (dp_l)))) = ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_16 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left >= (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= (len + 1 )) ”
  &&  “ ((len + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (len + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (len + 1 ) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left >= (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyLengthsComplete vals_l dp_l total (len + 1 ) ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_16_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z)  (PreH1 : (left >= (total - len ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= (total - len ))) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH21 : (2 <= len)) (PreH22 : (0 <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH24 : (((@Zlength Z) (beads_l)) = n)) (PreH25 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH26 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH27 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLengthsComplete vals_l dp_l total (len + 1 ) )
.

Definition energyNecklace_entail_wit_17 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n 0 0 ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n 0 0 ) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l total (n + 1 ) ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_17_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyAnswerBest vals_l n 0 0 )
.

Definition energyNecklace_entail_wit_17_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z)  (PreH1 : (len > n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (((@Zlength Z) (beads_l)) = n)) (PreH11 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n )) (PreH13 : (0 <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Z) (vals_l)) = total)) (PreH16 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH19 : (((@Zlength Z) (beads_l)) = n)) (PreH20 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH21 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH22 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyLengthsComplete vals_l dp_l total (n + 1 ) )
.

Definition energyNecklace_entail_wit_18 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (0 <= ((((start * width ) + start ) + n ) - 1 )) ”
  &&  “ (((((start * width ) + start ) + n ) - 1 ) < (total * width )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n start answer ) ”
  &&  “ (EnergyIntervalBest vals_l_2 start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l_2 0) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0) ) ”
  &&  “ (((((start * total ) + start ) + n ) - 1 ) < ((2 * n ) * total )) ”
  &&  emp
).

Definition energyNecklace_entail_wit_18_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0) )
.

Definition energyNecklace_entail_wit_18_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (((((start * total ) + start ) + n ) - 1 ) < ((2 * n ) * total ))
.

Definition energyNecklace_entail_wit_19 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ ((Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l_2 0)) ”
  &&  “ (0 <= (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0)) ”
  &&  “ ((Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n start answer ) ”
  &&  “ (EnergyIntervalBest vals_l_2 start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ ((Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0) <= 2100000000) ”
  &&  “ (0 <= (Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0)) ”
  &&  emp
).

Definition energyNecklace_entail_wit_19_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0) <= 2100000000)
.

Definition energyNecklace_entail_wit_19_split_goal_2 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (0 <= (Znth ((((start * total ) + start ) + n ) - 1 ) dp_l 0))
.

Definition energyNecklace_entail_wit_20_1 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value > answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l_2 0)) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 2100000000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyIntervalBest vals_l_2 start ((start + n ) - 1 ) value ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n (start + 1 ) value ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value > answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n (start + 1 ) value ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_20_1_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value > answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyAnswerBest vals_l n (start + 1 ) value )
.

Definition energyNecklace_entail_wit_20_2 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l_2 0)) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 2100000000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyIntervalBest vals_l_2 start ((start + n ) - 1 ) value ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n (start + 1 ) answer ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n (start + 1 ) answer ) ”
  &&  emp
).

Definition energyNecklace_entail_wit_20_2_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH11 : (0 <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n )) (PreH16 : (0 <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Z) (vals_l)) = total)) (PreH19 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH20 : (1 <= (n + 1 ))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH22 : (EnergyValsDuplicated beads_l vals_l n )) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (width = total)) (PreH25 : (0 <= start)) (PreH26 : (start <= n)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer )) (PreH30 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH31 : (((@Zlength Z) (beads_l)) = n)) (PreH32 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH33 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH34 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (EnergyAnswerBest vals_l n (start + 1 ) answer )
.

Definition energyNecklace_entail_wit_21 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (value: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))) (PreH10 : (0 <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n )) (PreH17 : (0 <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Z) (vals_l)) = total)) (PreH20 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH21 : (1 <= (n + 1 ))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH23 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) value )) (PreH24 : (EnergyValsDuplicated beads_l vals_l n )) (PreH25 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH26 : (width = total)) (PreH27 : (0 <= (start + 1 ))) (PreH28 : ((start + 1 ) <= n)) (PreH29 : (0 <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1 ) answer )) (PreH32 : (((@Zlength Z) (beads_l)) = n)) (PreH33 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH34 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH35 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  EX (vals_l_2: (@list Z))  (dp_l_2: (@list Z)) ,
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l_2)) = total) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1 ) ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l_2 n ) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l_2 n (start + 1 ) answer ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l_2 )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_entail_wit_22 :=
(
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (EnergyNecklaceAnswer beads_l n answer ) ”
  &&  (IntArray.full beads n beads_l )
  **  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |->_)
) \/
(
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (EnergyNecklaceAnswer beads_l n answer ) ”
  &&  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
).

Definition energyNecklace_entail_wit_22_split_goal_1 :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (EnergyNecklaceAnswer beads_l n answer ) ”
.

Definition energyNecklace_entail_wit_22_split_goal_spatial :=
forall (beads_l: (@list Z)) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (start >= n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (0 <= start)) (PreH9 : (start <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Z) (beads_l)) = n)) (PreH13 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n )) (PreH15 : (0 <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Z) (vals_l)) = total)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (1 <= (n + 1 ))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH21 : (EnergyValsDuplicated beads_l vals_l n )) (PreH22 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH23 : (width = total)) (PreH24 : (0 <= start)) (PreH25 : (start <= n)) (PreH26 : (0 <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  (IntArray.undef_full ( &( "vals" ) ) 200 )
  **  (IntArray.undef_full ( &( "dp" ) ) 40000 )
.

Definition energyNecklace_return_wit_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (result: Z)  (PreH1 : (EnergyNecklaceAnswer beads_l n result )),
  (IntArray.full beads n beads_l )
|--
  “ (EnergyNecklaceAnswer beads_l n result ) ”
  &&  (IntArray.full beads n beads_l )
.

Definition energyNecklace_partial_solve_wit_1 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) i total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (i < n) ”
  &&  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l)) = i) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((beads + (i * sizeof(INT)))) # Int  |-> (Znth i beads_l 0))
  **  (IntArray.missing_i beads i 0 n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) i total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_2 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH13 : (((@Zlength Z) (beads_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH15 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH16 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) i total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (i < n) ”
  &&  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l)) = i) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (i) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "vals" ) ) (i + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 i vals_l )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_3 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (i < n) ”
  &&  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l)) = (n + i )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((beads + (i * sizeof(INT)))) # Int  |-> (Znth i beads_l 0))
  **  (IntArray.missing_i beads i 0 n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_4 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (vals_l)) = (n + i ))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) )) (PreH13 : ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (n + i ) total )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (i < n) ”
  &&  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (vals_l)) = (n + i )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (0) (n) (vals_l)) ((@sublist Z) (0) (n) (beads_l)) ) ”
  &&  “ ((@Forall2 Z Z) (@eq Z) ((@sublist Z) (n) ((n + i )) (vals_l)) ((@sublist Z) (0) (i) (beads_l)) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((n + i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "vals" ) ) ((n + i ) + 1 ) total )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.seg ( &( "vals" ) ) 0 (n + i ) vals_l )
  **  (IntArray.undef_full ( &( "dp" ) ) (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_5 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (i: Z)  (PreH1 : (i < (total * width ))) (PreH2 : (total = (2 * n ))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Z) (beads_l)) = n)) (PreH9 : (((@Zlength Z) (dp_l)) = i)) (PreH10 : (0 <= i)) (PreH11 : (i <= (total * width ))) (PreH12 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (((@Zlength Z) (beads_l)) = n)) (PreH15 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH16 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH17 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) i (total * width ) )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (i < (total * width )) ”
  &&  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = i) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (total * width )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) (total * width ) )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_6 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((left * width ) + split ) * sizeof(INT)))) # Int  |-> (Znth ((left * width ) + split ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) ((left * width ) + split ) 0 (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_7 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + ((((split + 1 ) * width ) + right ) * sizeof(INT)))) # Int  |-> (Znth (((split + 1 ) * width ) + right ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) (((split + 1 ) * width ) + right ) 0 (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_8 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + (left * sizeof(INT)))) # Int  |-> (Znth left vals_l 0))
  **  (IntArray.missing_i ( &( "vals" ) ) left 0 total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_9 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((split + 1 ) * sizeof(INT)))) # Int  |-> (Znth (split + 1 ) vals_l 0))
  **  (IntArray.missing_i ( &( "vals" ) ) (split + 1 ) 0 total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_10 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (split: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : (0 <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1 ) < total)) (PreH17 : (0 <= ((left * width ) + split ))) (PreH18 : (((left * width ) + split ) < (total * width ))) (PreH19 : (0 <= (((split + 1 ) * width ) + right ))) (PreH20 : ((((split + 1 ) * width ) + right ) < (total * width ))) (PreH21 : (0 <= left)) (PreH22 : (left < total)) (PreH23 : (0 <= (split + 1 ))) (PreH24 : ((split + 1 ) < total)) (PreH25 : (0 <= (right + 1 ))) (PreH26 : ((right + 1 ) < total)) (PreH27 : (((@Zlength Z) (beads_l)) = n)) (PreH28 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n )) (PreH30 : (0 <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Z) (vals_l)) = total)) (PreH33 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH36 : (2 <= len)) (PreH37 : (0 <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH39 : ((left + len ) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len ) - 1 ))) (PreH42 : (0 <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best )) (PreH45 : (((@Zlength Z) (beads_l)) = n)) (PreH46 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH47 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH48 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split < right) ”
  &&  “ (0 <= right) ”
  &&  “ (right < total) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + split )) ”
  &&  “ (((left * width ) + split ) < (total * width )) ”
  &&  “ (0 <= (((split + 1 ) * width ) + right )) ”
  &&  “ ((((split + 1 ) * width ) + right ) < (total * width )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < total) ”
  &&  “ (0 <= (split + 1 )) ”
  &&  “ ((split + 1 ) < total) ”
  &&  “ (0 <= (right + 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= split) ”
  &&  “ (split <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left split best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((right + 1 ) * sizeof(INT)))) # Int  |-> (Znth (right + 1 ) vals_l 0))
  **  (IntArray.missing_i ( &( "vals" ) ) (right + 1 ) 0 total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_11 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (len: Z) (left: Z) (right: Z) (best: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < (total - len ))) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : ((right + 1 ) < total)) (PreH13 : (0 <= ((left * width ) + right ))) (PreH14 : (((left * width ) + right ) < (total * width ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Z) (beads_l)) = n)) (PreH18 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n )) (PreH20 : (0 <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Z) (vals_l)) = total)) (PreH23 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len )) (PreH26 : (2 <= len)) (PreH27 : (0 <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left )) (PreH29 : ((left + len ) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len ) - 1 ))) (PreH32 : (0 <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best )) (PreH35 : (EnergyIntervalBest vals_l left right best )) (PreH36 : (((@Zlength Z) (beads_l)) = n)) (PreH37 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH38 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH39 : forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (total - len )) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ ((right + 1 ) < total) ”
  &&  “ (0 <= ((left * width ) + right )) ”
  &&  “ (((left * width ) + right ) < (total * width )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= len) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width len ) ”
  &&  “ (2 <= len) ”
  &&  “ (0 <= left) ”
  &&  “ (EnergyLeftComplete vals_l dp_l width len left ) ”
  &&  “ ((left + len ) <= total) ”
  &&  “ (left <= right) ”
  &&  “ (right <= ((left + len ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2100000000) ”
  &&  “ (EnergySplitBest vals_l dp_l width len left right best ) ”
  &&  “ (EnergyIntervalBest vals_l left right best ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((left * width ) + right ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) ((left * width ) + right ) 0 (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Definition energyNecklace_partial_solve_wit_12 :=
forall (beads_l: (@list Z)) (beads: Z) (n: Z) (vals_l: (@list Z)) (dp_l: (@list Z)) (total: Z) (width: Z) (start: Z) (answer: Z)  (PreH1 : (total = (2 * n ))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (0 <= ((((start * width ) + start ) + n ) - 1 ))) (PreH10 : (((((start * width ) + start ) + n ) - 1 ) < (total * width ))) (PreH11 : (((@Zlength Z) (beads_l)) = n)) (PreH12 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n )) (PreH14 : (0 <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Z) (vals_l)) = total)) (PreH17 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH18 : (1 <= (n + 1 ))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1 ) )) (PreH20 : (EnergyValsDuplicated beads_l vals_l n )) (PreH21 : (((@Zlength Z) (dp_l)) = (total * width ))) (PreH22 : (width = total)) (PreH23 : (0 <= start)) (PreH24 : (start <= n)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer )) (PreH28 : (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) )) (PreH29 : (((@Zlength Z) (beads_l)) = n)) (PreH30 : ((@Forall Z) (Z.le (1)) beads_l )) (PreH31 : ((@Forall Z) (Z.ge (1000)) beads_l )) (PreH32 : forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000))),
  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.full ( &( "dp" ) ) (total * width ) dp_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
|--
  “ (total = (2 * n )) ”
  &&  “ (width = total) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (8 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (0 <= ((((start * width ) + start ) + n ) - 1 )) ”
  &&  “ (((((start * width ) + start ) + n ) - 1 ) < (total * width )) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (0 <= total) ”
  &&  “ (width = total) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (EnergyLengthsComplete vals_l dp_l width (n + 1 ) ) ”
  &&  “ (EnergyValsDuplicated beads_l vals_l n ) ”
  &&  “ (((@Zlength Z) (dp_l)) = (total * width )) ”
  &&  “ (width = total) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 2100000000) ”
  &&  “ (EnergyAnswerBest vals_l n start answer ) ”
  &&  “ (EnergyIntervalBest vals_l start ((start + n ) - 1 ) (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0) ) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start_2 : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start_2)) /\ (start_2 < n)) /\ (EnergyIntervalPlan ev start_2 ((start_2 + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((((start * width ) + start ) + n ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((start * width ) + start ) + n ) - 1 ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) ((((start * width ) + start ) + n ) - 1 ) 0 (total * width ) dp_l )
  **  (IntArray.full beads n beads_l )
  **  (IntArray.full ( &( "vals" ) ) total vals_l )
  **  (IntArray.undef_seg ( &( "vals" ) ) (2 * n ) 200 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((2 * n ) * (2 * n ) ) 40000 )
.

Module Type VC_Correct.


Axiom proof_of_energyNecklace_safety_wit_1 : energyNecklace_safety_wit_1.
Axiom proof_of_energyNecklace_safety_wit_2 : energyNecklace_safety_wit_2.
Axiom proof_of_energyNecklace_safety_wit_3 : energyNecklace_safety_wit_3.
Axiom proof_of_energyNecklace_safety_wit_4 : energyNecklace_safety_wit_4.
Axiom proof_of_energyNecklace_safety_wit_5 : energyNecklace_safety_wit_5.
Axiom proof_of_energyNecklace_safety_wit_6 : energyNecklace_safety_wit_6.
Axiom proof_of_energyNecklace_safety_wit_7 : energyNecklace_safety_wit_7.
Axiom proof_of_energyNecklace_safety_wit_8 : energyNecklace_safety_wit_8.
Axiom proof_of_energyNecklace_safety_wit_9 : energyNecklace_safety_wit_9.
Axiom proof_of_energyNecklace_safety_wit_10 : energyNecklace_safety_wit_10.
Axiom proof_of_energyNecklace_safety_wit_11 : energyNecklace_safety_wit_11.
Axiom proof_of_energyNecklace_safety_wit_12 : energyNecklace_safety_wit_12.
Axiom proof_of_energyNecklace_safety_wit_13 : energyNecklace_safety_wit_13.
Axiom proof_of_energyNecklace_safety_wit_14 : energyNecklace_safety_wit_14.
Axiom proof_of_energyNecklace_safety_wit_15 : energyNecklace_safety_wit_15.
Axiom proof_of_energyNecklace_safety_wit_16 : energyNecklace_safety_wit_16.
Axiom proof_of_energyNecklace_safety_wit_17 : energyNecklace_safety_wit_17.
Axiom proof_of_energyNecklace_safety_wit_18 : energyNecklace_safety_wit_18.
Axiom proof_of_energyNecklace_safety_wit_19 : energyNecklace_safety_wit_19.
Axiom proof_of_energyNecklace_safety_wit_20 : energyNecklace_safety_wit_20.
Axiom proof_of_energyNecklace_safety_wit_21 : energyNecklace_safety_wit_21.
Axiom proof_of_energyNecklace_safety_wit_22 : energyNecklace_safety_wit_22.
Axiom proof_of_energyNecklace_safety_wit_23 : energyNecklace_safety_wit_23.
Axiom proof_of_energyNecklace_safety_wit_24 : energyNecklace_safety_wit_24.
Axiom proof_of_energyNecklace_safety_wit_25 : energyNecklace_safety_wit_25.
Axiom proof_of_energyNecklace_safety_wit_26 : energyNecklace_safety_wit_26.
Axiom proof_of_energyNecklace_safety_wit_27 : energyNecklace_safety_wit_27.
Axiom proof_of_energyNecklace_safety_wit_28 : energyNecklace_safety_wit_28.
Axiom proof_of_energyNecklace_safety_wit_29 : energyNecklace_safety_wit_29.
Axiom proof_of_energyNecklace_safety_wit_30 : energyNecklace_safety_wit_30.
Axiom proof_of_energyNecklace_safety_wit_31 : energyNecklace_safety_wit_31.
Axiom proof_of_energyNecklace_safety_wit_32 : energyNecklace_safety_wit_32.
Axiom proof_of_energyNecklace_safety_wit_33 : energyNecklace_safety_wit_33.
Axiom proof_of_energyNecklace_safety_wit_34 : energyNecklace_safety_wit_34.
Axiom proof_of_energyNecklace_safety_wit_35 : energyNecklace_safety_wit_35.
Axiom proof_of_energyNecklace_safety_wit_36 : energyNecklace_safety_wit_36.
Axiom proof_of_energyNecklace_safety_wit_37 : energyNecklace_safety_wit_37.
Axiom proof_of_energyNecklace_safety_wit_38 : energyNecklace_safety_wit_38.
Axiom proof_of_energyNecklace_safety_wit_39 : energyNecklace_safety_wit_39.
Axiom proof_of_energyNecklace_safety_wit_40 : energyNecklace_safety_wit_40.
Axiom proof_of_energyNecklace_safety_wit_41 : energyNecklace_safety_wit_41.
Axiom proof_of_energyNecklace_safety_wit_42 : energyNecklace_safety_wit_42.
Axiom proof_of_energyNecklace_safety_wit_43 : energyNecklace_safety_wit_43.
Axiom proof_of_energyNecklace_safety_wit_44 : energyNecklace_safety_wit_44.
Axiom proof_of_energyNecklace_safety_wit_45 : energyNecklace_safety_wit_45.
Axiom proof_of_energyNecklace_safety_wit_46 : energyNecklace_safety_wit_46.
Axiom proof_of_energyNecklace_safety_wit_47 : energyNecklace_safety_wit_47.
Axiom proof_of_energyNecklace_safety_wit_48 : energyNecklace_safety_wit_48.
Axiom proof_of_energyNecklace_safety_wit_49 : energyNecklace_safety_wit_49.
Axiom proof_of_energyNecklace_safety_wit_50 : energyNecklace_safety_wit_50.
Axiom proof_of_energyNecklace_safety_wit_51 : energyNecklace_safety_wit_51.
Axiom proof_of_energyNecklace_safety_wit_52 : energyNecklace_safety_wit_52.
Axiom proof_of_energyNecklace_entail_wit_1 : energyNecklace_entail_wit_1.
Axiom proof_of_energyNecklace_entail_wit_2 : energyNecklace_entail_wit_2.
Axiom proof_of_energyNecklace_entail_wit_3 : energyNecklace_entail_wit_3.
Axiom proof_of_energyNecklace_entail_wit_4 : energyNecklace_entail_wit_4.
Axiom proof_of_energyNecklace_entail_wit_5 : energyNecklace_entail_wit_5.
Axiom proof_of_energyNecklace_entail_wit_6 : energyNecklace_entail_wit_6.
Axiom proof_of_energyNecklace_entail_wit_7 : energyNecklace_entail_wit_7.
Axiom proof_of_energyNecklace_entail_wit_8 : energyNecklace_entail_wit_8.
Axiom proof_of_energyNecklace_entail_wit_9 : energyNecklace_entail_wit_9.
Axiom proof_of_energyNecklace_entail_wit_10 : energyNecklace_entail_wit_10.
Axiom proof_of_energyNecklace_entail_wit_11 : energyNecklace_entail_wit_11.
Axiom proof_of_energyNecklace_entail_wit_12_1 : energyNecklace_entail_wit_12_1.
Axiom proof_of_energyNecklace_entail_wit_12_2 : energyNecklace_entail_wit_12_2.
Axiom proof_of_energyNecklace_entail_wit_13 : energyNecklace_entail_wit_13.
Axiom proof_of_energyNecklace_entail_wit_14 : energyNecklace_entail_wit_14.
Axiom proof_of_energyNecklace_entail_wit_15 : energyNecklace_entail_wit_15.
Axiom proof_of_energyNecklace_entail_wit_16 : energyNecklace_entail_wit_16.
Axiom proof_of_energyNecklace_entail_wit_17 : energyNecklace_entail_wit_17.
Axiom proof_of_energyNecklace_entail_wit_18 : energyNecklace_entail_wit_18.
Axiom proof_of_energyNecklace_entail_wit_19 : energyNecklace_entail_wit_19.
Axiom proof_of_energyNecklace_entail_wit_20_1 : energyNecklace_entail_wit_20_1.
Axiom proof_of_energyNecklace_entail_wit_20_2 : energyNecklace_entail_wit_20_2.
Axiom proof_of_energyNecklace_entail_wit_21 : energyNecklace_entail_wit_21.
Axiom proof_of_energyNecklace_entail_wit_22 : energyNecklace_entail_wit_22.
Axiom proof_of_energyNecklace_return_wit_1 : energyNecklace_return_wit_1.
Axiom proof_of_energyNecklace_partial_solve_wit_1 : energyNecklace_partial_solve_wit_1.
Axiom proof_of_energyNecklace_partial_solve_wit_2 : energyNecklace_partial_solve_wit_2.
Axiom proof_of_energyNecklace_partial_solve_wit_3 : energyNecklace_partial_solve_wit_3.
Axiom proof_of_energyNecklace_partial_solve_wit_4 : energyNecklace_partial_solve_wit_4.
Axiom proof_of_energyNecklace_partial_solve_wit_5 : energyNecklace_partial_solve_wit_5.
Axiom proof_of_energyNecklace_partial_solve_wit_6 : energyNecklace_partial_solve_wit_6.
Axiom proof_of_energyNecklace_partial_solve_wit_7 : energyNecklace_partial_solve_wit_7.
Axiom proof_of_energyNecklace_partial_solve_wit_8 : energyNecklace_partial_solve_wit_8.
Axiom proof_of_energyNecklace_partial_solve_wit_9 : energyNecklace_partial_solve_wit_9.
Axiom proof_of_energyNecklace_partial_solve_wit_10 : energyNecklace_partial_solve_wit_10.
Axiom proof_of_energyNecklace_partial_solve_wit_11 : energyNecklace_partial_solve_wit_11.
Axiom proof_of_energyNecklace_partial_solve_wit_12 : energyNecklace_partial_solve_wit_12.

End VC_Correct.
