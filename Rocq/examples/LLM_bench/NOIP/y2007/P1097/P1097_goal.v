From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Import P1097_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Import P1097_c_program_spec.
Import P1097_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1097.P1097_lib.
Local Open Scope sac_scope.

(*----- Function sift_down -----*)

Definition sift_down_safety_wit_1 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root <= root_2)) (PreH5 : (root_2 < end_)) (PreH6 : (end_ <= n)) (PreH7 : (Permutation initial current )) (PreH8 : (SiftReady current root end_ root_2 )) (PreH9 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_down_safety_wit_2 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root <= root_2)) (PreH5 : (root_2 < end_)) (PreH6 : (end_ <= n)) (PreH7 : (Permutation initial current )) (PreH8 : (SiftReady current root end_ root_2 )) (PreH9 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_down_safety_wit_3 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root <= root_2)) (PreH5 : (root_2 < end_)) (PreH6 : (end_ <= n)) (PreH7 : (Permutation initial current )) (PreH8 : (SiftReady current root end_ root_2 )) (PreH9 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_down_safety_wit_4 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root <= root_2)) (PreH5 : (root_2 < end_)) (PreH6 : (end_ <= n)) (PreH7 : (Permutation initial current )) (PreH8 : (SiftReady current root end_ root_2 )) (PreH9 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_down_safety_wit_5 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_down_safety_wit_6 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_down_safety_wit_7 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_down_safety_wit_8 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_down_safety_wit_9 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_down_safety_wit_10 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) < end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full values n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_down_safety_wit_11 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_down_safety_wit_12 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_down_safety_wit_13 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_down_safety_wit_14 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_down_entail_wit_1 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root < end_)) (PreH5 : (end_ <= n)) (PreH6 : (SiftReady initial root end_ root )),
  (IntArray.full values n initial )
|--
  EX (current: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (IntArray.full values n current )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root < end_)) (PreH5 : (end_ <= n)) (PreH6 : (SiftReady initial root end_ root )),
  TT && emp 
|--
  “ (Permutation initial initial ) ”
  &&  emp
).

Definition sift_down_entail_wit_1_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root < end_)) (PreH5 : (end_ <= n)) (PreH6 : (SiftReady initial root end_ root )),
  (Permutation initial initial )
.

Definition sift_down_entail_wit_2_1 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= (((2 * root_2 ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (SiftReady current_2 root end_ (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current_2 end_ )) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) end_ )) ”
  &&  “ (SiftReady ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) root end_ (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ (Permutation initial ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) ) ”
  &&  emp
).

Definition sift_down_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) end_ ))
.

Definition sift_down_entail_wit_2_1_split_goal_2 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (SiftReady ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) root end_ (((2 * root_2 ) + 1 ) + 1 ) )
.

Definition sift_down_entail_wit_2_1_split_goal_3 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (Permutation initial ((@replace_Znth Z) ((((2 * root_2 ) + 1 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)))) )
.

Definition sift_down_entail_wit_2_2 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (SiftReady current_2 root end_ ((2 * root_2 ) + 1 ) ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current_2 end_ )) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) end_ )) ”
  &&  “ (SiftReady ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) root end_ ((2 * root_2 ) + 1 ) ) ”
  &&  “ (Permutation initial ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) ) ”
  &&  emp
).

Definition sift_down_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) end_ ))
.

Definition sift_down_entail_wit_2_2_split_goal_2 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (SiftReady ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) root end_ ((2 * root_2 ) + 1 ) )
.

Definition sift_down_entail_wit_2_2_split_goal_3 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (Permutation initial ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) )
.

Definition sift_down_entail_wit_2_3 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (SiftReady current_2 root end_ ((2 * root_2 ) + 1 ) ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current_2 end_ )) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) end_ )) ”
  &&  “ (SiftReady ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) root end_ ((2 * root_2 ) + 1 ) ) ”
  &&  “ (Permutation initial ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) ) ”
  &&  emp
).

Definition sift_down_entail_wit_2_3_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  ((OrderedSuffix initial end_ ) -> (OrderedSuffix ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) end_ ))
.

Definition sift_down_entail_wit_2_3_split_goal_2 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (SiftReady ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) root end_ ((2 * root_2 ) + 1 ) )
.

Definition sift_down_entail_wit_2_3_split_goal_3 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (Permutation initial ((@replace_Znth Z) (((2 * root_2 ) + 1 )) ((Znth root_2 current 0)) (((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)))) )
.

Definition sift_down_return_wit_1 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) >= end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  EX (after: (@list Z)) ,
  “ (Permutation initial after ) ”
  &&  “ (HeapRange after root end_ ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix after end_ )) ”
  &&  (IntArray.full values n after )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) >= end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ (HeapRange current root end_ ) ”
  &&  emp
).

Definition sift_down_return_wit_1_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) >= end_)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= root_2)) (PreH6 : (root_2 < end_)) (PreH7 : (end_ <= n)) (PreH8 : (Permutation initial current )) (PreH9 : (SiftReady current root end_ root_2 )) (PreH10 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (HeapRange current root end_ )
.

Definition sift_down_return_wit_2 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  EX (after: (@list Z)) ,
  “ (Permutation initial after ) ”
  &&  “ (HeapRange after root end_ ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix after end_ )) ”
  &&  (IntArray.full values n after )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ (HeapRange current root end_ ) ”
  &&  emp
).

Definition sift_down_return_wit_2_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (HeapRange current root end_ )
.

Definition sift_down_return_wit_3 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  EX (after: (@list Z)) ,
  “ (Permutation initial after ) ”
  &&  “ (HeapRange after root end_ ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix after end_ )) ”
  &&  (IntArray.full values n after )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ (HeapRange current root end_ ) ”
  &&  emp
).

Definition sift_down_return_wit_3_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (HeapRange current root end_ )
.

Definition sift_down_return_wit_4 :=
(
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  EX (after: (@list Z)) ,
  “ (Permutation initial after ) ”
  &&  “ (HeapRange after root end_ ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix after end_ )) ”
  &&  (IntArray.full values n after )
) \/
(
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  TT && emp 
|--
  “ (HeapRange current root end_ ) ”
  &&  emp
).

Definition sift_down_return_wit_4_split_goal_1 :=
forall (n: Z) (initial: (@list Z)) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) >= (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (HeapRange current root end_ )
.

Definition sift_down_partial_solve_wit_1 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) current 0))
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_2 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))
  **  (IntArray.missing_i values (((2 * root_2 ) + 1 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_3 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_4 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_5 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_6 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))
  **  (IntArray.missing_i values (((2 * root_2 ) + 1 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_7 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH2 : (((2 * root_2 ) + 1 ) < end_)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < end_)) (PreH8 : (end_ <= n)) (PreH9 : (Permutation initial current )) (PreH10 : (SiftReady current root end_ root_2 )) (PreH11 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) current 0))
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_8 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) current 0))
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_9 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_10 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_11 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 current 0))
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_12 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))
  **  (IntArray.missing_i values (((2 * root_2 ) + 1 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_13 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_14 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) current 0))
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_15 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_16 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) current 0))
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n current )
.

Definition sift_down_partial_solve_wit_17 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n current )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values root_2 0 n current )
.

Definition sift_down_partial_solve_wit_18 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)) )
|--
  “ ((Znth root_2 current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values (((2 * root_2 ) + 1 ) + 1 ) 0 n ((@replace_Znth Z) (root_2) ((Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) (current)) )
.

Definition sift_down_partial_solve_wit_19 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) >= end_)) (PreH3 : (((2 * root_2 ) + 1 ) < end_)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 < end_)) (PreH9 : (end_ <= n)) (PreH10 : (Permutation initial current )) (PreH11 : (SiftReady current root end_ root_2 )) (PreH12 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)) )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) >= end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n ((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)) )
.

Definition sift_down_partial_solve_wit_20 :=
forall (n: Z) (initial: (@list Z)) (values: Z) (root: Z) (end_: Z) (current: (@list Z)) (root_2: Z)  (PreH1 : ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0))) (PreH2 : ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0))) (PreH3 : ((((2 * root_2 ) + 1 ) + 1 ) < end_)) (PreH4 : (((2 * root_2 ) + 1 ) < end_)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < end_)) (PreH10 : (end_ <= n)) (PreH11 : (Permutation initial current )) (PreH12 : (SiftReady current root end_ root_2 )) (PreH13 : ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ ))),
  (IntArray.full values n ((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)) )
|--
  “ ((Znth root_2 current 0) < (Znth ((2 * root_2 ) + 1 ) current 0)) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) current 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) current 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) < end_) ”
  &&  “ (((2 * root_2 ) + 1 ) < end_) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (SiftReady current root end_ root_2 ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix current end_ )) ”
  &&  (((values + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values ((2 * root_2 ) + 1 ) 0 n ((@replace_Znth Z) (root_2) ((Znth ((2 * root_2 ) + 1 ) current 0)) (current)) )
.

(*----- Function sort_values -----*)

Definition sort_values_safety_wit_1 :=
forall (initial: (@list Z)) (values: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full values n initial )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sort_values_safety_wit_2 :=
forall (initial: (@list Z)) (values: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full values n initial )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sort_values_safety_wit_3 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= root)) (PreH4 : (root <= (n ÷ 2 ))) (PreH5 : (Permutation initial current )) (PreH6 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_values_safety_wit_4 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ ((root - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (root - 1 )) ”
.

Definition sort_values_safety_wit_5 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_values_safety_wit_6 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after (root - 1 ) n )) (PreH3 : ((OrderedSuffix current n ) -> (OrderedSuffix after n ))) (PreH4 : (root > 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= (n ÷ 2 ))) (PreH9 : (Permutation initial current )) (PreH10 : (HeapRange current root n )),
  (IntArray.full values n after )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ ((root - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (root - 1 )) ”
.

Definition sort_values_safety_wit_7 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after (root - 1 ) n )) (PreH3 : ((OrderedSuffix current n ) -> (OrderedSuffix after n ))) (PreH4 : (root > 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= (n ÷ 2 ))) (PreH9 : (Permutation initial current )) (PreH10 : (HeapRange current root n )),
  (IntArray.full values n after )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_values_safety_wit_8 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full values n current )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition sort_values_safety_wit_9 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full values n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_values_safety_wit_10 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= end_)) (PreH4 : (end_ < n)) (PreH5 : (Permutation initial current )) (PreH6 : (HeapRange current 0 (end_ + 1 ) )) (PreH7 : (OrderedSuffix current (end_ + 1 ) )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full values n current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_values_safety_wit_11 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  ((( &( "saved" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full values n current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_values_safety_wit_12 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n current )
  **  ((( &( "saved" ) )) # Int  |-> (Znth 0 current 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_values_safety_wit_13 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 < end_)) (PreH4 : (end_ < n)) (PreH5 : (Permutation initial current )) (PreH6 : (saved = (Znth end_ current 0))) (PreH7 : (SiftReady current 0 end_ 0 )) (PreH8 : (OrderedSuffix current end_ )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  (IntArray.full values n current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_values_safety_wit_14 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (IntArray.full values n after )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
|--
  “ ((end_ - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ - 1 )) ”
.

Definition sort_values_safety_wit_15 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (IntArray.full values n after )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "end" ) )) # Int  |-> end_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_values_entail_wit_1 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  (IntArray.full values n initial )
|--
  EX (current: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  “ ((n ÷ 2 ) <= (n ÷ 2 )) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current (n ÷ 2 ) n ) ”
  &&  (IntArray.full values n current )
) \/
(
forall (initial: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  TT && emp 
|--
  “ (HeapRange initial (n ÷ 2 ) n ) ”
  &&  “ (Permutation initial initial ) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  emp
).

Definition sort_values_entail_wit_1_split_goal_1 :=
forall (initial: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  (HeapRange initial (n ÷ 2 ) n )
.

Definition sort_values_entail_wit_1_split_goal_2 :=
forall (initial: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  (Permutation initial initial )
.

Definition sort_values_entail_wit_1_split_goal_3 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)),
  (0 <= (n ÷ 2 ))
.

Definition sort_values_entail_wit_2 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after (root - 1 ) n )) (PreH3 : ((OrderedSuffix current n ) -> (OrderedSuffix after n ))) (PreH4 : (root > 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= (n ÷ 2 ))) (PreH9 : (Permutation initial current )) (PreH10 : (HeapRange current root n )),
  (IntArray.full values n after )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (root - 1 )) ”
  &&  “ ((root - 1 ) <= (n ÷ 2 )) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (HeapRange current_2 (root - 1 ) n ) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (root: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after (root - 1 ) n )) (PreH3 : ((OrderedSuffix current n ) -> (OrderedSuffix after n ))) (PreH4 : (root > 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= (n ÷ 2 ))) (PreH9 : (Permutation initial current )) (PreH10 : (HeapRange current root n )),
  TT && emp 
|--
  “ (Permutation initial after ) ”
  &&  emp
).

Definition sort_values_entail_wit_2_split_goal_1 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (root: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after (root - 1 ) n )) (PreH3 : ((OrderedSuffix current n ) -> (OrderedSuffix after n ))) (PreH4 : (root > 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= root)) (PreH8 : (root <= (n ÷ 2 ))) (PreH9 : (Permutation initial current )) (PreH10 : (HeapRange current root n )),
  (Permutation initial after )
.

Definition sort_values_entail_wit_3 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  (IntArray.full values n current )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (HeapRange current_2 0 ((n - 1 ) + 1 ) ) ”
  &&  “ (OrderedSuffix current_2 ((n - 1 ) + 1 ) ) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  TT && emp 
|--
  “ (OrderedSuffix current ((n - 1 ) + 1 ) ) ”
  &&  “ (HeapRange current 0 ((n - 1 ) + 1 ) ) ”
  &&  emp
).

Definition sort_values_entail_wit_3_split_goal_1 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  (OrderedSuffix current ((n - 1 ) + 1 ) )
.

Definition sort_values_entail_wit_3_split_goal_2 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  (HeapRange current 0 ((n - 1 ) + 1 ) )
.

Definition sort_values_entail_wit_4 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 < end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ ((Znth 0 current 0) = (Znth end_ current_2 0)) ”
  &&  “ (SiftReady current_2 0 end_ 0 ) ”
  &&  “ (OrderedSuffix current_2 end_ ) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  TT && emp 
|--
  “ (OrderedSuffix ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) end_ ) ”
  &&  “ (SiftReady ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) 0 end_ 0 ) ”
  &&  “ ((Znth 0 current 0) = (Znth end_ ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) 0)) ”
  &&  “ (Permutation initial ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) ) ”
  &&  emp
).

Definition sort_values_entail_wit_4_split_goal_1 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (OrderedSuffix ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) end_ )
.

Definition sort_values_entail_wit_4_split_goal_2 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (SiftReady ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) 0 end_ 0 )
.

Definition sort_values_entail_wit_4_split_goal_3 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  ((Znth 0 current 0) = (Znth end_ ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) 0))
.

Definition sort_values_entail_wit_4_split_goal_4 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (Permutation initial ((@replace_Znth Z) (end_) ((Znth 0 current 0)) (((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)))) )
.

Definition sort_values_entail_wit_5 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (IntArray.full values n after )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (end_ - 1 )) ”
  &&  “ ((end_ - 1 ) < n) ”
  &&  “ (Permutation initial current_2 ) ”
  &&  “ (HeapRange current_2 0 ((end_ - 1 ) + 1 ) ) ”
  &&  “ (OrderedSuffix current_2 ((end_ - 1 ) + 1 ) ) ”
  &&  (IntArray.full values n current_2 )
) \/
(
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  TT && emp 
|--
  “ (OrderedSuffix after ((end_ - 1 ) + 1 ) ) ”
  &&  “ (HeapRange after 0 ((end_ - 1 ) + 1 ) ) ”
  &&  “ (Permutation initial after ) ”
  &&  emp
).

Definition sort_values_entail_wit_5_split_goal_1 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (OrderedSuffix after ((end_ - 1 ) + 1 ) )
.

Definition sort_values_entail_wit_5_split_goal_2 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (HeapRange after 0 ((end_ - 1 ) + 1 ) )
.

Definition sort_values_entail_wit_5_split_goal_3 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z) (after: (@list Z))  (PreH1 : (Permutation current after )) (PreH2 : (HeapRange after 0 end_ )) (PreH3 : ((OrderedSuffix current end_ ) -> (OrderedSuffix after end_ ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 < end_)) (PreH7 : (end_ < n)) (PreH8 : (Permutation initial current )) (PreH9 : (saved = (Znth end_ current 0))) (PreH10 : (SiftReady current 0 end_ 0 )) (PreH11 : (OrderedSuffix current end_ )),
  (Permutation initial after )
.

Definition sort_values_return_wit_1 :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n current )
|--
  EX (sorted: (@list Z)) ,
  “ (Permutation initial sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  (IntArray.full values n sorted )
) \/
(
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  TT && emp 
|--
  “ (increasing current ) ”
  &&  emp
).

Definition sort_values_return_wit_1_split_goal_1 :=
forall (initial: (@list Z)) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (increasing current )
.

Definition sort_values_partial_solve_wit_1_pure :=
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ (SiftReady current (root - 1 ) n (root - 1 ) ) ”
  &&  “ ((root - 1 ) < n) ”
) \/
(
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (root > 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= root)) (PreH9 : (root <= (n ÷ 2 ))) (PreH10 : (Permutation initial current )) (PreH11 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ ((root - 1 ) < n) ”
  &&  “ (SiftReady current (root - 1 ) n (root - 1 ) ) ”
).

Definition sort_values_partial_solve_wit_1_pure_split_goal_1 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (root > 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= root)) (PreH9 : (root <= (n ÷ 2 ))) (PreH10 : (Permutation initial current )) (PreH11 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ ((root - 1 ) < n) ”
.

Definition sort_values_partial_solve_wit_1_pure_split_goal_2 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (root > 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= root)) (PreH9 : (root <= (n ÷ 2 ))) (PreH10 : (Permutation initial current )) (PreH11 : (HeapRange current root n )),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full values n current )
|--
  “ (SiftReady current (root - 1 ) n (root - 1 ) ) ”
.

Definition sort_values_partial_solve_wit_1_aux :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (root: Z)  (PreH1 : (root > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= root)) (PreH5 : (root <= (n ÷ 2 ))) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current root n )),
  (IntArray.full values n current )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (root - 1 )) ”
  &&  “ ((root - 1 ) < n) ”
  &&  “ (n <= n) ”
  &&  “ (SiftReady current (root - 1 ) n (root - 1 ) ) ”
  &&  “ (root > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= (n ÷ 2 )) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current root n ) ”
  &&  (IntArray.full values n current )
.

Definition sort_values_partial_solve_wit_1 := sort_values_partial_solve_wit_1_pure -> sort_values_partial_solve_wit_1_aux.

Definition sort_values_partial_solve_wit_2 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n current )
|--
  “ (end_ > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current 0 (end_ + 1 ) ) ”
  &&  “ (OrderedSuffix current (end_ + 1 ) ) ”
  &&  (((values + (0 * sizeof(INT)))) # Int  |-> (Znth 0 current 0))
  **  (IntArray.missing_i values 0 0 n current )
.

Definition sort_values_partial_solve_wit_3 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n current )
|--
  “ (end_ > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current 0 (end_ + 1 ) ) ”
  &&  “ (OrderedSuffix current (end_ + 1 ) ) ”
  &&  (((values + (end_ * sizeof(INT)))) # Int  |-> (Znth end_ current 0))
  **  (IntArray.missing_i values end_ 0 n current )
.

Definition sort_values_partial_solve_wit_4 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n current )
|--
  “ (end_ > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current 0 (end_ + 1 ) ) ”
  &&  “ (OrderedSuffix current (end_ + 1 ) ) ”
  &&  (((values + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values 0 0 n current )
.

Definition sort_values_partial_solve_wit_5 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z)  (PreH1 : (end_ > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= end_)) (PreH5 : (end_ < n)) (PreH6 : (Permutation initial current )) (PreH7 : (HeapRange current 0 (end_ + 1 ) )) (PreH8 : (OrderedSuffix current (end_ + 1 ) )),
  (IntArray.full values n ((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)) )
|--
  “ (end_ > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (HeapRange current 0 (end_ + 1 ) ) ”
  &&  “ (OrderedSuffix current (end_ + 1 ) ) ”
  &&  (((values + (end_ * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values end_ 0 n ((@replace_Znth Z) (0) ((Znth end_ current 0)) (current)) )
.

Definition sort_values_partial_solve_wit_6 :=
forall (initial: (@list Z)) (values: Z) (n: Z) (current: (@list Z)) (end_: Z) (saved: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 < end_)) (PreH4 : (end_ < n)) (PreH5 : (Permutation initial current )) (PreH6 : (saved = (Znth end_ current 0))) (PreH7 : (SiftReady current 0 end_ 0 )) (PreH8 : (OrderedSuffix current end_ )),
  (IntArray.full values n current )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (SiftReady current 0 end_ 0 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 < end_) ”
  &&  “ (end_ < n) ”
  &&  “ (Permutation initial current ) ”
  &&  “ (saved = (Znth end_ current 0)) ”
  &&  “ (SiftReady current 0 end_ 0 ) ”
  &&  “ (OrderedSuffix current end_ ) ”
  &&  (IntArray.full values n current )
.

(*----- Function count_frequencies -----*)

Definition count_frequencies_safety_wit_1 :=
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((DistinctValueCount (input)) <= 10000)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (1500000000)) input )),
  ((( &( "groups" ) )) # Int  |->_)
  **  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_frequencies_safety_wit_2 :=
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((DistinctValueCount (input)) <= 10000)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (1500000000)) input )),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "groups" ) )) # Int  |-> 0)
  **  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_frequencies_safety_wit_3 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  ((( &( "end" ) )) # Int  |->_)
  **  (IntArray.full values n sorted )
  **  ((( &( "value" ) )) # Int  |-> (Znth start sorted 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition count_frequencies_safety_wit_4 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  ((( &( "end" ) )) # Int  |->_)
  **  (IntArray.full values n sorted )
  **  ((( &( "value" ) )) # Int  |-> (Znth start sorted 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_frequencies_safety_wit_5 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) = value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition count_frequencies_safety_wit_6 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) = value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_frequencies_safety_wit_7 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values n sorted )
  **  (IntArray.full counts n frequencies )
|--
  “ ((end_ - start ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ - start )) ”
.

Definition count_frequencies_safety_wit_8 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full counts n frequencies )
|--
  “ ((end_ - start ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ - start )) ”
.

Definition count_frequencies_safety_wit_9 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values n sorted )
|--
  “ ((groups + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (groups + 1 )) ”
.

Definition count_frequencies_safety_wit_10 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_frequencies_safety_wit_11 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((groups + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (groups + 1 )) ”
.

Definition count_frequencies_safety_wit_12 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distinct" ) )) # Ptr  |-> distinct)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "groups" ) )) # Int  |-> groups)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_frequencies_entail_wit_1 :=
(
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((DistinctValueCount (input)) <= 10000)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (1500000000)) input )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )
|--
  EX (sorted_2: (@list Z))  (keys: (@list Z))  (frequencies: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((0 < 0) -> (0 < 0)) ”
  &&  “ (((0 < 0) /\ (0 < n)) -> ((Znth (0 - 1 ) sorted_2 0) < (Znth 0 sorted_2 0))) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (0) (sorted_2)) ((@sublist Z) (0) (0) (keys)) ((@sublist Z) (0) (0) (frequencies)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
) \/
(
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((DistinctValueCount (input)) <= 10000)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (1500000000)) input )),
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Z) (0) (0) (sorted)) ((@sublist Z) (0) (0) (old_distinct)) ((@sublist Z) (0) (0) (old_counts)) ) ”
  &&  emp
).

Definition count_frequencies_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((DistinctValueCount (input)) <= 10000)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (1500000000)) input )),
  (FrequencyTable ((@sublist Z) (0) (0) (sorted)) ((@sublist Z) (0) (0) (old_distinct)) ((@sublist Z) (0) (0) (old_counts)) )
.

Definition count_frequencies_entail_wit_2 :=
(
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (frequencies_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted_2 0) < (Znth start sorted_2 0))) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ ((Znth start sorted 0) = (Znth start sorted_2 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < (start + 1 ))) -> ((Znth i sorted_2 0) = (Znth start sorted 0))) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted_2)) ((@sublist Z) (0) (groups) (keys_2)) ((@sublist Z) (0) (groups) (frequencies_2)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys_2 )
  **  (IntArray.full counts n frequencies_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  TT && emp 
|--
  “ forall (i : Z), (((start <= i) /\ (i < (start + 1 ))) -> ((Znth i sorted 0) = (Znth start sorted 0))) ”
  &&  emp
).

Definition count_frequencies_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  forall (i : Z), (((start <= i) /\ (i < (start + 1 ))) -> ((Znth i sorted 0) = (Znth start sorted 0)))
.

Definition count_frequencies_entail_wit_3 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) = value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (frequencies_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted_2 0) < (Znth start sorted_2 0))) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (value = (Znth start sorted_2 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < (end_ + 1 ))) -> ((Znth i sorted_2 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted_2)) ((@sublist Z) (0) (groups) (keys_2)) ((@sublist Z) (0) (groups) (frequencies_2)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys_2 )
  **  (IntArray.full counts n frequencies_2 )
.

Definition count_frequencies_entail_wit_4_1 :=
(
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (frequencies_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (groups + 1 )) ”
  &&  “ ((groups + 1 ) <= end_) ”
  &&  “ (end_ <= n) ”
  &&  “ ((0 < end_) -> (0 < (groups + 1 ))) ”
  &&  “ (((0 < end_) /\ (end_ < n)) -> ((Znth (end_ - 1 ) sorted_2 0) < (Znth end_ sorted_2 0))) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (end_) (sorted_2)) ((@sublist Z) (0) ((groups + 1 )) (keys_2)) ((@sublist Z) (0) ((groups + 1 )) (frequencies_2)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys_2 )
  **  (IntArray.full counts n frequencies_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Z) (0) (end_) (sorted)) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) (value) (keys)))) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)))) ) ”
  &&  emp
).

Definition count_frequencies_entail_wit_4_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (FrequencyTable ((@sublist Z) (0) (end_) (sorted)) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) (value) (keys)))) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)))) )
.

Definition count_frequencies_entail_wit_4_2 :=
(
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full counts n ((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)) )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (frequencies_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (groups + 1 )) ”
  &&  “ ((groups + 1 ) <= end_) ”
  &&  “ (end_ <= n) ”
  &&  “ ((0 < end_) -> (0 < (groups + 1 ))) ”
  &&  “ (((0 < end_) /\ (end_ < n)) -> ((Znth (end_ - 1 ) sorted_2 0) < (Znth end_ sorted_2 0))) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (end_) (sorted_2)) ((@sublist Z) (0) ((groups + 1 )) (keys_2)) ((@sublist Z) (0) ((groups + 1 )) (frequencies_2)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys_2 )
  **  (IntArray.full counts n frequencies_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Z) (0) (end_) (sorted)) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) (value) (keys)))) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)))) ) ”
  &&  “ (((0 < end_) /\ (end_ < n)) -> ((Znth (end_ - 1 ) sorted 0) < (Znth end_ sorted 0))) ”
  &&  emp
).

Definition count_frequencies_entail_wit_4_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (FrequencyTable ((@sublist Z) (0) (end_) (sorted)) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) (value) (keys)))) ((@sublist Z) (0) ((groups + 1 )) (((@replace_Znth Z) (groups) ((end_ - start )) (frequencies)))) )
.

Definition count_frequencies_entail_wit_4_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (((0 < end_) /\ (end_ < n)) -> ((Znth (end_ - 1 ) sorted 0) < (Znth end_ sorted 0)))
.

Definition count_frequencies_return_wit_1 :=
(
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (frequencies_2: (@list Z)) ,
  “ (1 <= groups) ”
  &&  “ (groups <= n) ”
  &&  “ (FrequencyTable input ((@sublist Z) (0) (groups) (keys_2)) ((@sublist Z) (0) (groups) (frequencies_2)) ) ”
  &&  (IntArray.full values n sorted_2 )
  **  (IntArray.full distinct n keys_2 )
  **  (IntArray.full counts n frequencies_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  TT && emp 
|--
  “ (FrequencyTable input ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  emp
).

Definition count_frequencies_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (FrequencyTable input ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )
.

Definition count_frequencies_partial_solve_wit_1 :=
forall (input: (@list Z)) (old_distinct: (@list Z)) (old_counts: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((DistinctValueCount (input)) <= 10000)) (PreH4 : ((@Forall Z) (Z.le (0)) input )) (PreH5 : ((@Forall Z) (Z.ge (1500000000)) input )),
  (IntArray.full values n input )
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((DistinctValueCount (input)) <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (1500000000)) input ) ”
  &&  (IntArray.full values n input )
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )
.

Definition count_frequencies_partial_solve_wit_2 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z)  (PreH1 : (start < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start <= n)) (PreH7 : ((0 < start) -> (0 < groups))) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ (start < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start <= n) ”
  &&  “ ((0 < start) -> (0 < groups)) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((values + (start * sizeof(INT)))) # Int  |-> (Znth start sorted 0))
  **  (IntArray.missing_i values start 0 n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
.

Definition count_frequencies_partial_solve_wit_3 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ (end_ < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (value = (Znth start sorted 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((values + (end_ * sizeof(INT)))) # Int  |-> (Znth end_ sorted 0))
  **  (IntArray.missing_i values end_ 0 n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
.

Definition count_frequencies_partial_solve_wit_4 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ (end_ >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (value = (Znth start sorted 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((distinct + (groups * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i distinct groups 0 n keys )
  **  (IntArray.full values n sorted )
  **  (IntArray.full counts n frequencies )
.

Definition count_frequencies_partial_solve_wit_5 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )
|--
  “ ((Znth end_ sorted 0) <> value) ”
  &&  “ (end_ < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (value = (Znth start sorted 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((distinct + (groups * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i distinct groups 0 n keys )
  **  (IntArray.full values n sorted )
  **  (IntArray.full counts n frequencies )
.

Definition count_frequencies_partial_solve_wit_6 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : (end_ >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= groups)) (PreH5 : (groups <= start)) (PreH6 : (start < end_)) (PreH7 : (end_ <= n)) (PreH8 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH9 : (Permutation input sorted )) (PreH10 : (increasing sorted )) (PreH11 : (value = (Znth start sorted 0))) (PreH12 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH13 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
  **  (IntArray.full counts n frequencies )
|--
  “ (end_ >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (value = (Znth start sorted 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((counts + (groups * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counts groups 0 n frequencies )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
.

Definition count_frequencies_partial_solve_wit_7 :=
forall (input: (@list Z)) (values: Z) (n: Z) (distinct: Z) (counts: Z) (sorted: (@list Z)) (keys: (@list Z)) (frequencies: (@list Z)) (groups: Z) (start: Z) (end_: Z) (value: Z)  (PreH1 : ((Znth end_ sorted 0) <> value)) (PreH2 : (end_ < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= groups)) (PreH6 : (groups <= start)) (PreH7 : (start < end_)) (PreH8 : (end_ <= n)) (PreH9 : (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0)))) (PreH10 : (Permutation input sorted )) (PreH11 : (increasing sorted )) (PreH12 : (value = (Znth start sorted 0))) (PreH13 : forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value))) (PreH14 : (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) )),
  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
  **  (IntArray.full counts n frequencies )
|--
  “ ((Znth end_ sorted 0) <> value) ”
  &&  “ (end_ < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= groups) ”
  &&  “ (groups <= start) ”
  &&  “ (start < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (((0 < start) /\ (start < n)) -> ((Znth (start - 1 ) sorted 0) < (Znth start sorted 0))) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (value = (Znth start sorted 0)) ”
  &&  “ forall (i : Z), (((start <= i) /\ (i < end_)) -> ((Znth i sorted 0) = value)) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (start) (sorted)) ((@sublist Z) (0) (groups) (keys)) ((@sublist Z) (0) (groups) (frequencies)) ) ”
  &&  (((counts + (groups * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counts groups 0 n frequencies )
  **  (IntArray.full distinct n ((@replace_Znth Z) (groups) (value) (keys)) )
  **  (IntArray.full values n sorted )
.

Module Type VC_Correct.


Axiom proof_of_sift_down_safety_wit_1 : sift_down_safety_wit_1.
Axiom proof_of_sift_down_safety_wit_2 : sift_down_safety_wit_2.
Axiom proof_of_sift_down_safety_wit_3 : sift_down_safety_wit_3.
Axiom proof_of_sift_down_safety_wit_4 : sift_down_safety_wit_4.
Axiom proof_of_sift_down_safety_wit_5 : sift_down_safety_wit_5.
Axiom proof_of_sift_down_safety_wit_6 : sift_down_safety_wit_6.
Axiom proof_of_sift_down_safety_wit_7 : sift_down_safety_wit_7.
Axiom proof_of_sift_down_safety_wit_8 : sift_down_safety_wit_8.
Axiom proof_of_sift_down_safety_wit_9 : sift_down_safety_wit_9.
Axiom proof_of_sift_down_safety_wit_10 : sift_down_safety_wit_10.
Axiom proof_of_sift_down_safety_wit_11 : sift_down_safety_wit_11.
Axiom proof_of_sift_down_safety_wit_12 : sift_down_safety_wit_12.
Axiom proof_of_sift_down_safety_wit_13 : sift_down_safety_wit_13.
Axiom proof_of_sift_down_safety_wit_14 : sift_down_safety_wit_14.
Axiom proof_of_sift_down_entail_wit_1 : sift_down_entail_wit_1.
Axiom proof_of_sift_down_entail_wit_2_1 : sift_down_entail_wit_2_1.
Axiom proof_of_sift_down_entail_wit_2_2 : sift_down_entail_wit_2_2.
Axiom proof_of_sift_down_entail_wit_2_3 : sift_down_entail_wit_2_3.
Axiom proof_of_sift_down_return_wit_1 : sift_down_return_wit_1.
Axiom proof_of_sift_down_return_wit_2 : sift_down_return_wit_2.
Axiom proof_of_sift_down_return_wit_3 : sift_down_return_wit_3.
Axiom proof_of_sift_down_return_wit_4 : sift_down_return_wit_4.
Axiom proof_of_sift_down_partial_solve_wit_1 : sift_down_partial_solve_wit_1.
Axiom proof_of_sift_down_partial_solve_wit_2 : sift_down_partial_solve_wit_2.
Axiom proof_of_sift_down_partial_solve_wit_3 : sift_down_partial_solve_wit_3.
Axiom proof_of_sift_down_partial_solve_wit_4 : sift_down_partial_solve_wit_4.
Axiom proof_of_sift_down_partial_solve_wit_5 : sift_down_partial_solve_wit_5.
Axiom proof_of_sift_down_partial_solve_wit_6 : sift_down_partial_solve_wit_6.
Axiom proof_of_sift_down_partial_solve_wit_7 : sift_down_partial_solve_wit_7.
Axiom proof_of_sift_down_partial_solve_wit_8 : sift_down_partial_solve_wit_8.
Axiom proof_of_sift_down_partial_solve_wit_9 : sift_down_partial_solve_wit_9.
Axiom proof_of_sift_down_partial_solve_wit_10 : sift_down_partial_solve_wit_10.
Axiom proof_of_sift_down_partial_solve_wit_11 : sift_down_partial_solve_wit_11.
Axiom proof_of_sift_down_partial_solve_wit_12 : sift_down_partial_solve_wit_12.
Axiom proof_of_sift_down_partial_solve_wit_13 : sift_down_partial_solve_wit_13.
Axiom proof_of_sift_down_partial_solve_wit_14 : sift_down_partial_solve_wit_14.
Axiom proof_of_sift_down_partial_solve_wit_15 : sift_down_partial_solve_wit_15.
Axiom proof_of_sift_down_partial_solve_wit_16 : sift_down_partial_solve_wit_16.
Axiom proof_of_sift_down_partial_solve_wit_17 : sift_down_partial_solve_wit_17.
Axiom proof_of_sift_down_partial_solve_wit_18 : sift_down_partial_solve_wit_18.
Axiom proof_of_sift_down_partial_solve_wit_19 : sift_down_partial_solve_wit_19.
Axiom proof_of_sift_down_partial_solve_wit_20 : sift_down_partial_solve_wit_20.
Axiom proof_of_sort_values_safety_wit_1 : sort_values_safety_wit_1.
Axiom proof_of_sort_values_safety_wit_2 : sort_values_safety_wit_2.
Axiom proof_of_sort_values_safety_wit_3 : sort_values_safety_wit_3.
Axiom proof_of_sort_values_safety_wit_4 : sort_values_safety_wit_4.
Axiom proof_of_sort_values_safety_wit_5 : sort_values_safety_wit_5.
Axiom proof_of_sort_values_safety_wit_6 : sort_values_safety_wit_6.
Axiom proof_of_sort_values_safety_wit_7 : sort_values_safety_wit_7.
Axiom proof_of_sort_values_safety_wit_8 : sort_values_safety_wit_8.
Axiom proof_of_sort_values_safety_wit_9 : sort_values_safety_wit_9.
Axiom proof_of_sort_values_safety_wit_10 : sort_values_safety_wit_10.
Axiom proof_of_sort_values_safety_wit_11 : sort_values_safety_wit_11.
Axiom proof_of_sort_values_safety_wit_12 : sort_values_safety_wit_12.
Axiom proof_of_sort_values_safety_wit_13 : sort_values_safety_wit_13.
Axiom proof_of_sort_values_safety_wit_14 : sort_values_safety_wit_14.
Axiom proof_of_sort_values_safety_wit_15 : sort_values_safety_wit_15.
Axiom proof_of_sort_values_entail_wit_1 : sort_values_entail_wit_1.
Axiom proof_of_sort_values_entail_wit_2 : sort_values_entail_wit_2.
Axiom proof_of_sort_values_entail_wit_3 : sort_values_entail_wit_3.
Axiom proof_of_sort_values_entail_wit_4 : sort_values_entail_wit_4.
Axiom proof_of_sort_values_entail_wit_5 : sort_values_entail_wit_5.
Axiom proof_of_sort_values_return_wit_1 : sort_values_return_wit_1.
Axiom proof_of_sort_values_partial_solve_wit_1_pure : sort_values_partial_solve_wit_1_pure.
Axiom proof_of_sort_values_partial_solve_wit_1 : sort_values_partial_solve_wit_1.
Axiom proof_of_sort_values_partial_solve_wit_2 : sort_values_partial_solve_wit_2.
Axiom proof_of_sort_values_partial_solve_wit_3 : sort_values_partial_solve_wit_3.
Axiom proof_of_sort_values_partial_solve_wit_4 : sort_values_partial_solve_wit_4.
Axiom proof_of_sort_values_partial_solve_wit_5 : sort_values_partial_solve_wit_5.
Axiom proof_of_sort_values_partial_solve_wit_6 : sort_values_partial_solve_wit_6.
Axiom proof_of_count_frequencies_safety_wit_1 : count_frequencies_safety_wit_1.
Axiom proof_of_count_frequencies_safety_wit_2 : count_frequencies_safety_wit_2.
Axiom proof_of_count_frequencies_safety_wit_3 : count_frequencies_safety_wit_3.
Axiom proof_of_count_frequencies_safety_wit_4 : count_frequencies_safety_wit_4.
Axiom proof_of_count_frequencies_safety_wit_5 : count_frequencies_safety_wit_5.
Axiom proof_of_count_frequencies_safety_wit_6 : count_frequencies_safety_wit_6.
Axiom proof_of_count_frequencies_safety_wit_7 : count_frequencies_safety_wit_7.
Axiom proof_of_count_frequencies_safety_wit_8 : count_frequencies_safety_wit_8.
Axiom proof_of_count_frequencies_safety_wit_9 : count_frequencies_safety_wit_9.
Axiom proof_of_count_frequencies_safety_wit_10 : count_frequencies_safety_wit_10.
Axiom proof_of_count_frequencies_safety_wit_11 : count_frequencies_safety_wit_11.
Axiom proof_of_count_frequencies_safety_wit_12 : count_frequencies_safety_wit_12.
Axiom proof_of_count_frequencies_entail_wit_1 : count_frequencies_entail_wit_1.
Axiom proof_of_count_frequencies_entail_wit_2 : count_frequencies_entail_wit_2.
Axiom proof_of_count_frequencies_entail_wit_3 : count_frequencies_entail_wit_3.
Axiom proof_of_count_frequencies_entail_wit_4_1 : count_frequencies_entail_wit_4_1.
Axiom proof_of_count_frequencies_entail_wit_4_2 : count_frequencies_entail_wit_4_2.
Axiom proof_of_count_frequencies_return_wit_1 : count_frequencies_return_wit_1.
Axiom proof_of_count_frequencies_partial_solve_wit_1 : count_frequencies_partial_solve_wit_1.
Axiom proof_of_count_frequencies_partial_solve_wit_2 : count_frequencies_partial_solve_wit_2.
Axiom proof_of_count_frequencies_partial_solve_wit_3 : count_frequencies_partial_solve_wit_3.
Axiom proof_of_count_frequencies_partial_solve_wit_4 : count_frequencies_partial_solve_wit_4.
Axiom proof_of_count_frequencies_partial_solve_wit_5 : count_frequencies_partial_solve_wit_5.
Axiom proof_of_count_frequencies_partial_solve_wit_6 : count_frequencies_partial_solve_wit_6.
Axiom proof_of_count_frequencies_partial_solve_wit_7 : count_frequencies_partial_solve_wit_7.

End VC_Correct.
