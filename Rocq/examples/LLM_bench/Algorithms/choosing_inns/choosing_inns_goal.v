From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_lib.
Local Open Scope sac.

Module Specs.
Module countChoosingInns.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (colors_l: (@list Z)),
ALL (costs_l: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32], i64)%ctype
  (fun '((_ as colors), ((_ as costs), ((_ as n), ((_ as k), (_ as p))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )))
  (fun '((_ as colors), ((_ as costs), ((_ as n), ((_ as k), (_ as p))))) retval =>
  (“ (InnsPairAnswer colors_l costs_l n p retval ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )))
  F.
End countChoosingInns.
Module copyCounts.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (seen_l: (@list Z)),
ALL (good_old: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as seen), ((_ as good), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_old )))
  (fun '((_ as seen), ((_ as good), (_ as k))) (_ : unit) =>
  ((IntArray.full seen k seen_l )
  **  (IntArray.full good k seen_l )))
  F.
End copyCounts.
Module initCounts.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as seen), ((_ as good), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  (IntArray.undef_full seen k )
  **  (IntArray.undef_full good k )))
  (fun '((_ as seen), ((_ as good), (_ as k))) (_ : unit) =>
  (EX (seen_l: (@list Z))  (good_l: (@list Z)) ,
  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_l )))
  F.
End initCounts.
End Specs.

Module FnPtrSpec.
Module countChoosingInns.
Definition default : Assertion :=
  func_ptr_spec ( &( "countChoosingInns" ) ) Specs.countChoosingInns.default.
End countChoosingInns.
Module copyCounts.
Definition default : Assertion :=
  func_ptr_spec ( &( "copyCounts" ) ) Specs.copyCounts.default.
End copyCounts.
Module initCounts.
Definition default : Assertion :=
  func_ptr_spec ( &( "initCounts" ) ) Specs.initCounts.default.
End initCounts.
End FnPtrSpec.

(*----- Function initCounts -----*)

Definition initCounts_safety_wit_1 :=
forall (seen: Z) (good: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.undef_full seen k )
  **  (IntArray.undef_full good k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition initCounts_safety_wit_2 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg seen 0 i seen_l )
  **  (IntArray.undef_seg seen i k )
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition initCounts_safety_wit_3 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition initCounts_safety_wit_4 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg good 0 (i + 1 ) ((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg good (i + 1 ) k )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition initCounts_safety_wit_5 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg good 0 (i + 1 ) ((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg good (i + 1 ) k )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition initCounts_entail_wit_1 :=
(
forall (seen: Z) (good: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  (IntArray.undef_full seen k )
  **  (IntArray.undef_full good k )
|--
  EX (seen_l: (@list Z))  (good_l: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l ) ”
  &&  (IntArray.seg seen 0 0 seen_l )
  **  (IntArray.undef_seg seen 0 k )
  **  (IntArray.seg good 0 0 good_l )
  **  (IntArray.undef_seg good 0 k )
) \/
(
forall (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (0)) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition initCounts_entail_wit_1_split_goal_1 :=
forall (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  ((@Forall Z) ((@eq Z) (0)) (@nil Z) )
.

Definition initCounts_entail_wit_1_split_goal_2 :=
forall (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition initCounts_entail_wit_1_split_goal_3 :=
forall (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  ((@Forall Z) ((@eq Z) (0)) (@nil Z) )
.

Definition initCounts_entail_wit_1_split_goal_4 :=
forall (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition initCounts_entail_wit_2 :=
(
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg good 0 (i + 1 ) ((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg good (i + 1 ) k )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = (i + 1 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = (i + 1 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l_2 ) ”
  &&  (IntArray.seg seen 0 (i + 1 ) seen_l_2 )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  (IntArray.seg good 0 (i + 1 ) good_l_2 )
  **  (IntArray.undef_seg good (i + 1 ) k )
) \/
(
forall (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (0)) ((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition initCounts_entail_wit_2_split_goal_1 :=
forall (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  ((@Forall Z) ((@eq Z) (0)) ((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))) )
.

Definition initCounts_entail_wit_2_split_goal_2 :=
forall (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (((@Zlength Z) (((@app Z) (good_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition initCounts_entail_wit_2_split_goal_3 :=
forall (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  ((@Forall Z) ((@eq Z) (0)) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
.

Definition initCounts_entail_wit_2_split_goal_4 :=
forall (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (((@Zlength Z) (((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition initCounts_return_wit_1 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg seen 0 i seen_l )
  **  (IntArray.undef_seg seen i k )
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l_2 ) ”
  &&  (IntArray.full seen k seen_l_2 )
  **  (IntArray.full good k good_l_2 )
.

Definition initCounts_partial_solve_wit_1 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg seen 0 i seen_l )
  **  (IntArray.undef_seg seen i k )
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
|--
  “ (i < k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = i) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = i) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l ) ”
  &&  (((seen + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  (IntArray.seg seen 0 i seen_l )
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
.

Definition initCounts_partial_solve_wit_2 :=
forall (seen: Z) (good: Z) (k: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = i)) (PreH7 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH8 : (((@Zlength Z) (good_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) good_l )),
  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  (IntArray.seg good 0 i good_l )
  **  (IntArray.undef_seg good i k )
|--
  “ (i < k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = i) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = i) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l ) ”
  &&  (((good + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg good (i + 1 ) k )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (seen_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) k )
  **  (IntArray.seg good 0 i good_l )
.

(*----- Function copyCounts -----*)

Definition copyCounts_safety_wit_1 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Z) (seen_l)) = k)) (PreH4 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH5 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH6 : (((@Zlength Z) (good_old)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) good_old )) (PreH8 : ((@Forall Z) (Z.ge (200000)) good_old )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copyCounts_safety_wit_2 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full good k ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) )
  **  (IntArray.full seen k seen_l )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition copyCounts_safety_wit_3 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full good k ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) )
  **  (IntArray.full seen k seen_l )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "good" ) )) # Ptr  |-> good)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition copyCounts_entail_wit_1 :=
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Z) (seen_l)) = k)) (PreH4 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH5 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH6 : (((@Zlength Z) (good_old)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) good_old )) (PreH8 : ((@Forall Z) (Z.ge (200000)) good_old )),
  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_old )
|--
  EX (good_cur: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  “ (((@Zlength Z) (good_cur)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_cur ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_cur ) ”
  &&  “ (InnsCopiedPrefix seen_l good_old good_cur 0 k ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_cur )
) \/
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Z) (seen_l)) = k)) (PreH4 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH5 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH6 : (((@Zlength Z) (good_old)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) good_old )) (PreH8 : ((@Forall Z) (Z.ge (200000)) good_old )),
  TT && emp 
|--
  “ (InnsCopiedPrefix seen_l good_old good_old 0 k ) ”
  &&  emp
).

Definition copyCounts_entail_wit_1_split_goal_1 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Z) (seen_l)) = k)) (PreH4 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH5 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH6 : (((@Zlength Z) (good_old)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) good_old )) (PreH8 : ((@Forall Z) (Z.ge (200000)) good_old )),
  (InnsCopiedPrefix seen_l good_old good_old 0 k )
.

Definition copyCounts_entail_wit_2 :=
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full good k ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) )
  **  (IntArray.full seen k seen_l )
|--
  EX (good_cur_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  “ (((@Zlength Z) (good_cur_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_cur_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_cur_2 ) ”
  &&  “ (InnsCopiedPrefix seen_l good_old good_cur_2 (i + 1 ) k ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_cur_2 )
) \/
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  TT && emp 
|--
  “ (InnsCopiedPrefix seen_l good_old ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)))) = k) ”
  &&  emp
).

Definition copyCounts_entail_wit_2_split_goal_1 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (InnsCopiedPrefix seen_l good_old ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) (i + 1 ) k )
.

Definition copyCounts_entail_wit_2_split_goal_2 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) )
.

Definition copyCounts_entail_wit_2_split_goal_3 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)) )
.

Definition copyCounts_entail_wit_2_split_goal_4 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth i seen_l 0)) (good_cur)))) = k)
.

Definition copyCounts_return_wit_1 :=
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_cur )
|--
  (IntArray.full seen k seen_l )
  **  (IntArray.full good k seen_l )
) \/
(
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  TT && emp 
|--
  “ (good_cur = seen_l) ”
  &&  emp
).

Definition copyCounts_return_wit_1_split_goal_1 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (good_cur = seen_l)
.

Definition copyCounts_partial_solve_wit_1 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_cur )
|--
  “ (i < k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  “ (((@Zlength Z) (good_cur)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_cur ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_cur ) ”
  &&  “ (InnsCopiedPrefix seen_l good_old good_cur i k ) ”
  &&  (((seen + (i * sizeof(INT)))) # Int  |-> (Znth i seen_l 0))
  **  (IntArray.missing_i seen i 0 k seen_l )
  **  (IntArray.full good k good_cur )
.

Definition copyCounts_partial_solve_wit_2 :=
forall (seen_l: (@list Z)) (good_old: (@list Z)) (seen: Z) (good: Z) (k: Z) (good_cur: (@list Z)) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : (0 <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Z) (seen_l)) = k)) (PreH7 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH8 : ((@Forall Z) (Z.ge (200000)) seen_l )) (PreH9 : (((@Zlength Z) (good_old)) = k)) (PreH10 : ((@Forall Z) (Z.le (0)) good_old )) (PreH11 : ((@Forall Z) (Z.ge (200000)) good_old )) (PreH12 : (((@Zlength Z) (good_cur)) = k)) (PreH13 : ((@Forall Z) (Z.le (0)) good_cur )) (PreH14 : ((@Forall Z) (Z.ge (200000)) good_cur )) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k )),
  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_cur )
|--
  “ (i < k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  “ (((@Zlength Z) (good_cur)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_cur ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_cur ) ”
  &&  “ (InnsCopiedPrefix seen_l good_old good_cur i k ) ”
  &&  (((good + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i good i 0 k good_cur )
  **  (IntArray.full seen k seen_l )
.

(*----- Function countChoosingInns -----*)

Definition countChoosingInns_safety_wit_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : (0 <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Z) (colors_l)) = n)) (PreH8 : (((@Zlength Z) (costs_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH10 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH11 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH12 : ((@Forall Z) (Z.ge (100)) costs_l )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  (IntArray.undef_full ( &( "good" ) ) 50 )
  **  (IntArray.undef_full ( &( "seen" ) ) 50 )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_2 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (answer: Z)  (PreH1 : (answer = 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_3 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (answer: Z)  (PreH1 : (answer = 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_4 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (answer: Z) (seen_l: (@list Z)) (good_l: (@list Z))  (PreH1 : (((@Zlength Z) (seen_l)) = k)) (PreH2 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH3 : (((@Zlength Z) (good_l)) = k)) (PreH4 : ((@Forall Z) ((@eq Z) (0)) good_l )) (PreH5 : (answer = 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : (0 <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Z) (colors_l)) = n)) (PreH13 : (((@Zlength Z) (costs_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH15 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH16 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH17 : ((@Forall Z) (Z.ge (100)) costs_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_l )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_5 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (Znth c seen_l 0) )) ”
.

Definition countChoosingInns_safety_wit_6 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth c seen_l 0) ))
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c seen_l 0) + 1 )) ”
.

Definition countChoosingInns_safety_wit_7 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth c seen_l 0) ))
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition countChoosingInns_safety_wit_8 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= cost)) (PreH16 : (cost <= p)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l )) (PreH43 : (((@Zlength Z) (seen_next)) = k)) (PreH44 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH45 : ((@Forall Z) (Z.ge (200000)) seen_next )) (PreH46 : (((@Zlength Z) (good_l)) = k)) (PreH47 : ((@Forall Z) (Z.le (0)) good_l )) (PreH48 : ((@Forall Z) (Z.ge (200000)) good_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_9 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= cost)) (PreH16 : (cost <= p)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l )) (PreH43 : (((@Zlength Z) (seen_next)) = k)) (PreH44 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH45 : ((@Forall Z) (Z.ge (200000)) seen_next )) (PreH46 : (((@Zlength Z) (good_l)) = k)) (PreH47 : ((@Forall Z) (Z.le (0)) good_l )) (PreH48 : ((@Forall Z) (Z.ge (200000)) good_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition countChoosingInns_safety_wit_10 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "good" ) ) k good_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (Znth c good_l 0) )) ”
.

Definition countChoosingInns_safety_wit_11 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth c good_l 0) ))
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c seen_l 0) + 1 )) ”
.

Definition countChoosingInns_safety_wit_12 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cost" ) )) # Int  |-> cost)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth c good_l 0) ))
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition countChoosingInns_safety_wit_13 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= c)) (PreH18 : (c < k)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH23 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH24 : (((@Zlength Z) (seen_next)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH26 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH27 : (((@Zlength Z) (seen_next)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH29 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next seen_next )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k seen_next )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition countChoosingInns_safety_wit_14 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= c)) (PreH18 : (c < k)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH23 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH24 : (((@Zlength Z) (seen_next)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH26 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH27 : (((@Zlength Z) (seen_next)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH29 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next seen_next )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k seen_next )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition countChoosingInns_safety_wit_15 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l 0) ) seen_l good_l )) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next good_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition countChoosingInns_safety_wit_16 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l 0) ) seen_l good_l )) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next good_l )),
  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition countChoosingInns_entail_wit_1 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : (0 <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Z) (colors_l)) = n)) (PreH8 : (((@Zlength Z) (costs_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH10 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH11 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH12 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.undef_full ( &( "good" ) ) 50 )
  **  (IntArray.undef_full ( &( "seen" ) ) 50 )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
|--
  “ (0 = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : (0 <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Z) (colors_l)) = n)) (PreH8 : (((@Zlength Z) (costs_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH10 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH11 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH12 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.undef_full ( &( "good" ) ) 50 )
  **  (IntArray.undef_full ( &( "seen" ) ) 50 )
|--
  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
).

Definition countChoosingInns_entail_wit_1_split_goal_spatial :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : (0 <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Z) (colors_l)) = n)) (PreH8 : (((@Zlength Z) (costs_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH10 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH11 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH12 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.undef_full ( &( "good" ) ) 50 )
  **  (IntArray.undef_full ( &( "seen" ) ) 50 )
|--
  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_entail_wit_2 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (answer: Z) (seen_l: (@list Z)) (good_l: (@list Z))  (PreH1 : (((@Zlength Z) (seen_l)) = k)) (PreH2 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH3 : (((@Zlength Z) (good_l)) = k)) (PreH4 : ((@Forall Z) ((@eq Z) (0)) good_l )) (PreH5 : (answer = 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : (0 <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Z) (colors_l)) = n)) (PreH13 : (((@Zlength Z) (costs_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH15 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH16 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH17 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_l )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l 0 k p answer seen_l_2 good_l_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l_2 )
  **  (IntArray.full ( &( "good" ) ) k good_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (answer: Z) (seen_l: (@list Z)) (good_l: (@list Z))  (PreH1 : (((@Zlength Z) (seen_l)) = k)) (PreH2 : ((@Forall Z) ((@eq Z) (0)) seen_l )) (PreH3 : (((@Zlength Z) (good_l)) = k)) (PreH4 : ((@Forall Z) ((@eq Z) (0)) good_l )) (PreH5 : (answer = 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : (0 <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Z) (colors_l)) = n)) (PreH13 : (((@Zlength Z) (costs_l)) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH15 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH16 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH17 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_l )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l 0 k p answer seen_l_2 good_l_2 ) ”
  &&  (IntArray.full ( &( "seen" ) ) k seen_l_2 )
  **  (IntArray.full ( &( "good" ) ) k good_l_2 )
).

Definition countChoosingInns_entail_wit_3 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full costs n costs_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ ((Znth i colors_l 0) = (Znth i colors_l 0)) ”
  &&  “ ((Znth i costs_l 0) = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (Znth i colors_l 0)) ”
  &&  “ ((Znth i colors_l 0) < k) ”
  &&  “ (0 <= (Znth i costs_l 0)) ”
  &&  “ ((Znth i costs_l 0) <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth (Znth i colors_l 0) seen_l_2 0)) ”
  &&  “ ((Znth (Znth i colors_l 0) seen_l_2 0) <= i) ”
  &&  “ (0 <= (Znth (Znth i colors_l 0) good_l_2 0)) ”
  &&  “ ((Znth (Znth i colors_l 0) good_l_2 0) <= i) ”
  &&  “ ((answer + (Znth (Znth i colors_l 0) seen_l_2 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth (Znth i colors_l 0) good_l_2 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (Znth i colors_l 0) seen_l_2 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l_2 good_l_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l_2 )
  **  (IntArray.full ( &( "good" ) ) k good_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  TT && emp 
|--
  “ (((Znth (Znth i colors_l 0) seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ ((answer + (Znth (Znth i colors_l 0) good_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth (Znth i colors_l 0) seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((Znth (Znth i colors_l 0) good_l 0) <= i) ”
  &&  “ (0 <= (Znth (Znth i colors_l 0) good_l 0)) ”
  &&  “ ((Znth (Znth i colors_l 0) seen_l 0) <= i) ”
  &&  “ (0 <= (Znth (Znth i colors_l 0) seen_l 0)) ”
  &&  “ ((Znth i costs_l 0) <= 100) ”
  &&  “ (0 <= (Znth i costs_l 0)) ”
  &&  “ ((Znth i colors_l 0) < k) ”
  &&  “ (0 <= (Znth i colors_l 0)) ”
  &&  emp
).

Definition countChoosingInns_entail_wit_3_split_goal_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (((Znth (Znth i colors_l 0) seen_l 0) + 1 ) <= INT_MAX)
.

Definition countChoosingInns_entail_wit_3_split_goal_2 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((answer + (Znth (Znth i colors_l 0) good_l 0) ) <= INT64_MAX)
.

Definition countChoosingInns_entail_wit_3_split_goal_3 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((answer + (Znth (Znth i colors_l 0) seen_l 0) ) <= INT64_MAX)
.

Definition countChoosingInns_entail_wit_3_split_goal_4 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((Znth (Znth i colors_l 0) good_l 0) <= i)
.

Definition countChoosingInns_entail_wit_3_split_goal_5 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (0 <= (Znth (Znth i colors_l 0) good_l 0))
.

Definition countChoosingInns_entail_wit_3_split_goal_6 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((Znth (Znth i colors_l 0) seen_l 0) <= i)
.

Definition countChoosingInns_entail_wit_3_split_goal_7 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (0 <= (Znth (Znth i colors_l 0) seen_l 0))
.

Definition countChoosingInns_entail_wit_3_split_goal_8 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((Znth i costs_l 0) <= 100)
.

Definition countChoosingInns_entail_wit_3_split_goal_9 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (0 <= (Znth i costs_l 0))
.

Definition countChoosingInns_entail_wit_3_split_goal_10 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((Znth i colors_l 0) < k)
.

Definition countChoosingInns_entail_wit_3_split_goal_11 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (0 <= (Znth i colors_l 0))
.

Definition countChoosingInns_entail_wit_4 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_next: (@list Z))  (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= (answer + (Znth c seen_l 0) )) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= 19999900000) ”
  &&  “ (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c seen_l 0) ) - (Znth c seen_l_2 0) ) seen_l_2 good_l_2 ) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_l_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) )
  **  (IntArray.full ( &( "good" ) ) k good_l )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= (answer + (Znth c seen_l 0) )) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= 19999900000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)))) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)) ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c seen_l 0) ) - (Znth c seen_l_2 0) ) seen_l_2 good_l_2 ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)))) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)) ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_l_2 ) ”
  &&  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2)) )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l_2 )
).

Definition countChoosingInns_entail_wit_5 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= cost)) (PreH16 : (cost <= p)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l )) (PreH43 : (((@Zlength Z) (seen_next)) = k)) (PreH44 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH45 : ((@Forall Z) (Z.ge (200000)) seen_next )) (PreH46 : (((@Zlength Z) (good_l)) = k)) (PreH47 : ((@Forall Z) (Z.le (0)) good_l )) (PreH48 : ((@Forall Z) (Z.ge (200000)) good_l )),
  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_next_2: (@list Z)) ,
  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_next_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next_2 ) ”
  &&  “ (((@Zlength Z) (seen_next_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next_2 seen_next_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next_2 )
  **  (IntArray.full ( &( "good" ) ) k seen_next_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= cost)) (PreH16 : (cost <= p)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l )) (PreH43 : (((@Zlength Z) (seen_next)) = k)) (PreH44 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH45 : ((@Forall Z) (Z.ge (200000)) seen_next )) (PreH46 : (((@Zlength Z) (good_l)) = k)) (PreH47 : ((@Forall Z) (Z.le (0)) good_l )) (PreH48 : ((@Forall Z) (Z.ge (200000)) good_l )),
  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k seen_next )
|--
  EX (seen_next_2: (@list Z)) ,
  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_next_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next_2 ) ”
  &&  “ (((@Zlength Z) (seen_next_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next_2 seen_next_2 ) ”
  &&  (IntArray.full ( &( "seen" ) ) k seen_next_2 )
  **  (IntArray.full ( &( "good" ) ) k seen_next_2 )
).

Definition countChoosingInns_entail_wit_6 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_next: (@list Z))  (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (p < cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= (answer + (Znth c good_l 0) )) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= 19999900000) ”
  &&  “ (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l_2 0) + 1 )) (seen_l_2))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l 0) ) - (Znth c good_l_2 0) ) seen_l_2 good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p (answer + (Znth c good_l 0) ) seen_next good_l_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k good_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  TT && emp 
|--
  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p (answer + (Znth c good_l 0) ) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l 0) ) - (Znth c good_l 0) ) seen_l good_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) = k) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= 19999900000) ”
  &&  emp
).

Definition countChoosingInns_entail_wit_6_split_goal_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (InnsPrefixCounts colors_l costs_l (i + 1 ) k p (answer + (Znth c good_l 0) ) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) good_l )
.

Definition countChoosingInns_entail_wit_6_split_goal_2 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l 0) ) - (Znth c good_l 0) ) seen_l good_l )
.

Definition countChoosingInns_entail_wit_6_split_goal_3 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((@Forall Z) (Z.ge ((i + 1 ))) good_l )
.

Definition countChoosingInns_entail_wit_6_split_goal_4 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) )
.

Definition countChoosingInns_entail_wit_6_split_goal_5 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)) )
.

Definition countChoosingInns_entail_wit_6_split_goal_6 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) = k)
.

Definition countChoosingInns_entail_wit_6_split_goal_7 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  ((answer + (Znth c good_l 0) ) <= 19999900000)
.

Definition countChoosingInns_entail_wit_7_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= c)) (PreH18 : (c < k)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH23 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH24 : (((@Zlength Z) (seen_next)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH26 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH27 : (((@Zlength Z) (seen_next)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH29 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next seen_next )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k seen_next )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_l: (@list Z))  (good_l: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_l good_l ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_entail_wit_7_2 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l 0) ) seen_l good_l )) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_next good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_next )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  EX (seen_l_2: (@list Z))  (good_l_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_l_2 ) ”
  &&  “ (((@Zlength Z) (good_l_2)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l_2 ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l (i + 1 ) k p answer seen_l_2 good_l_2 ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l_2 )
  **  (IntArray.full ( &( "good" ) ) k good_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_entail_wit_8 :=
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (InnsPairAnswer colors_l costs_l n p answer ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_full ( &( "seen" ) ) 50 )
  **  (IntArray.undef_full ( &( "good" ) ) 50 )
) \/
(
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (InnsPairAnswer colors_l costs_l n p answer ) ”
  &&  (IntArray.undef_full ( &( "seen" ) ) 50 )
  **  (IntArray.undef_full ( &( "good" ) ) 50 )
).

Definition countChoosingInns_entail_wit_8_split_goal_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (InnsPairAnswer colors_l costs_l n p answer ) ”
.

Definition countChoosingInns_entail_wit_8_split_goal_spatial :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  (IntArray.undef_full ( &( "seen" ) ) 50 )
  **  (IntArray.undef_full ( &( "good" ) ) 50 )
.

Definition countChoosingInns_return_wit_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (p: Z) (answer: Z)  (PreH1 : (InnsPairAnswer colors_l costs_l n p answer )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
|--
  “ (InnsPairAnswer colors_l costs_l n p answer ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
.

Definition countChoosingInns_partial_solve_wit_1 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (answer: Z)  (PreH1 : (answer = 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (answer = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  (IntArray.undef_full (( &( "seen" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.undef_full (( &( "good" ) ) + (0 * sizeof(INT))) k )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_2 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |-> (Znth i colors_l 0))
  **  (IntArray.missing_i colors i 0 n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_3 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : (0 <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Z) (colors_l)) = n)) (PreH9 : (((@Zlength Z) (costs_l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH11 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH12 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH13 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (colors_l)))) (PreH20 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH21 : (((@Zlength Z) (seen_l)) = k)) (PreH22 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH23 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH24 : (((@Zlength Z) (good_l)) = k)) (PreH25 : ((@Forall Z) (Z.le (0)) good_l )) (PreH26 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((costs + (i * sizeof(INT)))) # Int  |-> (Znth i costs_l 0))
  **  (IntArray.missing_i costs i 0 n costs_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_4 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost <= p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) c 0 k seen_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_5 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost <= p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) c 0 k seen_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_6 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost <= p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) c 0 k seen_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_7 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_next: (@list Z)) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (c = (Znth i colors_l 0))) (PreH2 : (cost = (Znth i costs_l 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : (0 <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Z) (colors_l)) = n)) (PreH10 : (((@Zlength Z) (costs_l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH12 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH13 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH14 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH15 : (0 <= cost)) (PreH16 : (cost <= p)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= c)) (PreH20 : (c < k)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l)))) (PreH24 : (0 <= i)) (PreH25 : (i <= ((@Zlength Z) (colors_l)))) (PreH26 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH27 : (((@Zlength Z) (seen_l)) = k)) (PreH28 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH29 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH30 : (((@Zlength Z) (good_l)) = k)) (PreH31 : ((@Forall Z) (Z.le (0)) good_l )) (PreH32 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH33 : (0 <= (i + 1 ))) (PreH34 : ((i + 1 ) <= ((@Zlength Z) (colors_l)))) (PreH35 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH36 : (((@Zlength Z) (seen_next)) = k)) (PreH37 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH38 : ((@Forall Z) (Z.ge ((i + 1 ))) seen_next )) (PreH39 : (((@Zlength Z) (good_l)) = k)) (PreH40 : ((@Forall Z) (Z.le (0)) good_l )) (PreH41 : ((@Forall Z) (Z.ge ((i + 1 ))) good_l )) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l )) (PreH43 : (((@Zlength Z) (seen_next)) = k)) (PreH44 : ((@Forall Z) (Z.le (0)) seen_next )) (PreH45 : ((@Forall Z) (Z.ge (200000)) seen_next )) (PreH46 : (((@Zlength Z) (good_l)) = k)) (PreH47 : ((@Forall Z) (Z.le (0)) good_l )) (PreH48 : ((@Forall Z) (Z.ge (200000)) good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_l ) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (seen_next = ((@replace_Znth Z) (c) (((Znth c seen_l 0) + 1 )) (seen_l))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l 0) ) seen_l good_l ) ”
  &&  “ (((@Zlength Z) (seen_next)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_next ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_next ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_l ) ”
  &&  (IntArray.full (( &( "seen" ) ) + (0 * sizeof(INT))) k seen_next )
  **  (IntArray.full (( &( "good" ) ) + (0 * sizeof(INT))) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_8 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost > p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "good" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c good_l 0))
  **  (IntArray.missing_i ( &( "good" ) ) c 0 k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_9 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost > p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) c 0 k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Definition countChoosingInns_partial_solve_wit_10 :=
forall (colors_l: (@list Z)) (costs_l: (@list Z)) (colors: Z) (costs: Z) (n: Z) (k: Z) (p: Z) (seen_l: (@list Z)) (good_l: (@list Z)) (c: Z) (i: Z) (cost: Z) (answer: Z)  (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l 0))) (PreH3 : (cost = (Znth i costs_l 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : (0 <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Z) (colors_l)) = n)) (PreH11 : (((@Zlength Z) (costs_l)) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) colors_l )) (PreH13 : ((@Forall Z) (Z.ge ((k - 1 ))) colors_l )) (PreH14 : ((@Forall Z) (Z.le (0)) costs_l )) (PreH15 : ((@Forall Z) (Z.ge (100)) costs_l )) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= c)) (PreH19 : (c < k)) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 100)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : (0 <= (Znth c seen_l 0))) (PreH25 : ((Znth c seen_l 0) <= i)) (PreH26 : (0 <= (Znth c good_l 0))) (PreH27 : ((Znth c good_l 0) <= i)) (PreH28 : ((answer + (Znth c seen_l 0) ) <= INT64_MAX)) (PreH29 : ((answer + (Znth c good_l 0) ) <= INT64_MAX)) (PreH30 : (((Znth c seen_l 0) + 1 ) <= INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= ((@Zlength Z) (colors_l)))) (PreH33 : (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l)))) (PreH34 : (((@Zlength Z) (seen_l)) = k)) (PreH35 : ((@Forall Z) (Z.le (0)) seen_l )) (PreH36 : ((@Forall Z) (Z.ge (i)) seen_l )) (PreH37 : (((@Zlength Z) (good_l)) = k)) (PreH38 : ((@Forall Z) (Z.le (0)) good_l )) (PreH39 : ((@Forall Z) (Z.ge (i)) good_l )) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l )),
  (IntArray.full ( &( "seen" ) ) k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
|--
  “ (cost > p) ”
  &&  “ (c = (Znth i colors_l 0)) ”
  &&  “ (cost = (Znth i costs_l 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 100) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (0 <= (Znth c seen_l 0)) ”
  &&  “ ((Znth c seen_l 0) <= i) ”
  &&  “ (0 <= (Znth c good_l 0)) ”
  &&  “ ((Znth c good_l 0) <= i) ”
  &&  “ ((answer + (Znth c seen_l 0) ) <= INT64_MAX) ”
  &&  “ ((answer + (Znth c good_l 0) ) <= INT64_MAX) ”
  &&  “ (((Znth c seen_l 0) + 1 ) <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (costs_l)) = ((@Zlength Z) (colors_l))) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_l ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) good_l ) ”
  &&  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l ) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) c 0 k seen_l )
  **  (IntArray.full ( &( "good" ) ) k good_l )
  **  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 50 )
  **  (IntArray.undef_seg ( &( "good" ) ) k 50 )
.

Module Type VC_Correct.


Axiom proof_of_initCounts_safety_wit_1 : initCounts_safety_wit_1.
Axiom proof_of_initCounts_safety_wit_2 : initCounts_safety_wit_2.
Axiom proof_of_initCounts_safety_wit_3 : initCounts_safety_wit_3.
Axiom proof_of_initCounts_safety_wit_4 : initCounts_safety_wit_4.
Axiom proof_of_initCounts_safety_wit_5 : initCounts_safety_wit_5.
Axiom proof_of_initCounts_entail_wit_1 : initCounts_entail_wit_1.
Axiom proof_of_initCounts_entail_wit_2 : initCounts_entail_wit_2.
Axiom proof_of_initCounts_return_wit_1 : initCounts_return_wit_1.
Axiom proof_of_initCounts_partial_solve_wit_1 : initCounts_partial_solve_wit_1.
Axiom proof_of_initCounts_partial_solve_wit_2 : initCounts_partial_solve_wit_2.
Axiom proof_of_copyCounts_safety_wit_1 : copyCounts_safety_wit_1.
Axiom proof_of_copyCounts_safety_wit_2 : copyCounts_safety_wit_2.
Axiom proof_of_copyCounts_safety_wit_3 : copyCounts_safety_wit_3.
Axiom proof_of_copyCounts_entail_wit_1 : copyCounts_entail_wit_1.
Axiom proof_of_copyCounts_entail_wit_2 : copyCounts_entail_wit_2.
Axiom proof_of_copyCounts_return_wit_1 : copyCounts_return_wit_1.
Axiom proof_of_copyCounts_partial_solve_wit_1 : copyCounts_partial_solve_wit_1.
Axiom proof_of_copyCounts_partial_solve_wit_2 : copyCounts_partial_solve_wit_2.
Axiom proof_of_countChoosingInns_safety_wit_1 : countChoosingInns_safety_wit_1.
Axiom proof_of_countChoosingInns_safety_wit_2 : countChoosingInns_safety_wit_2.
Axiom proof_of_countChoosingInns_safety_wit_3 : countChoosingInns_safety_wit_3.
Axiom proof_of_countChoosingInns_safety_wit_4 : countChoosingInns_safety_wit_4.
Axiom proof_of_countChoosingInns_safety_wit_5 : countChoosingInns_safety_wit_5.
Axiom proof_of_countChoosingInns_safety_wit_6 : countChoosingInns_safety_wit_6.
Axiom proof_of_countChoosingInns_safety_wit_7 : countChoosingInns_safety_wit_7.
Axiom proof_of_countChoosingInns_safety_wit_8 : countChoosingInns_safety_wit_8.
Axiom proof_of_countChoosingInns_safety_wit_9 : countChoosingInns_safety_wit_9.
Axiom proof_of_countChoosingInns_safety_wit_10 : countChoosingInns_safety_wit_10.
Axiom proof_of_countChoosingInns_safety_wit_11 : countChoosingInns_safety_wit_11.
Axiom proof_of_countChoosingInns_safety_wit_12 : countChoosingInns_safety_wit_12.
Axiom proof_of_countChoosingInns_safety_wit_13 : countChoosingInns_safety_wit_13.
Axiom proof_of_countChoosingInns_safety_wit_14 : countChoosingInns_safety_wit_14.
Axiom proof_of_countChoosingInns_safety_wit_15 : countChoosingInns_safety_wit_15.
Axiom proof_of_countChoosingInns_safety_wit_16 : countChoosingInns_safety_wit_16.
Axiom proof_of_countChoosingInns_entail_wit_1 : countChoosingInns_entail_wit_1.
Axiom proof_of_countChoosingInns_entail_wit_2 : countChoosingInns_entail_wit_2.
Axiom proof_of_countChoosingInns_entail_wit_3 : countChoosingInns_entail_wit_3.
Axiom proof_of_countChoosingInns_entail_wit_4 : countChoosingInns_entail_wit_4.
Axiom proof_of_countChoosingInns_entail_wit_5 : countChoosingInns_entail_wit_5.
Axiom proof_of_countChoosingInns_entail_wit_6 : countChoosingInns_entail_wit_6.
Axiom proof_of_countChoosingInns_entail_wit_7_1 : countChoosingInns_entail_wit_7_1.
Axiom proof_of_countChoosingInns_entail_wit_7_2 : countChoosingInns_entail_wit_7_2.
Axiom proof_of_countChoosingInns_entail_wit_8 : countChoosingInns_entail_wit_8.
Axiom proof_of_countChoosingInns_return_wit_1 : countChoosingInns_return_wit_1.
Axiom proof_of_countChoosingInns_partial_solve_wit_1 : countChoosingInns_partial_solve_wit_1.
Axiom proof_of_countChoosingInns_partial_solve_wit_2 : countChoosingInns_partial_solve_wit_2.
Axiom proof_of_countChoosingInns_partial_solve_wit_3 : countChoosingInns_partial_solve_wit_3.
Axiom proof_of_countChoosingInns_partial_solve_wit_4 : countChoosingInns_partial_solve_wit_4.
Axiom proof_of_countChoosingInns_partial_solve_wit_5 : countChoosingInns_partial_solve_wit_5.
Axiom proof_of_countChoosingInns_partial_solve_wit_6 : countChoosingInns_partial_solve_wit_6.
Axiom proof_of_countChoosingInns_partial_solve_wit_7 : countChoosingInns_partial_solve_wit_7.
Axiom proof_of_countChoosingInns_partial_solve_wit_8 : countChoosingInns_partial_solve_wit_8.
Axiom proof_of_countChoosingInns_partial_solve_wit_9 : countChoosingInns_partial_solve_wit_9.
Axiom proof_of_countChoosingInns_partial_solve_wit_10 : countChoosingInns_partial_solve_wit_10.

End VC_Correct.
