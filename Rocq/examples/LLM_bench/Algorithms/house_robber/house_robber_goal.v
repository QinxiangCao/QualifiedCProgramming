From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_lib.
Local Open Scope sac.

Module Specs.
Module rob.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums n l )))
  (fun '((_ as nums), (_ as n)) retval =>
  (“ (HouseRobberAnswer l retval ) ”
  &&  (IntArray.full nums n l )))
  F.
End rob.
End Specs.

Module FnPtrSpec.
Module rob.
Definition default : Assertion :=
  func_ptr_spec ( &( "rob" ) ) Specs.rob.default.
End rob.
End FnPtrSpec.

(*----- Function rob -----*)

Definition rob_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "prev2" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full nums n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rob_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "prev1" ) )) # Int  |->_)
  **  ((( &( "prev2" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full nums n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rob_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "prev1" ) )) # Int  |-> 0)
  **  ((( &( "prev2" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full nums n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rob_safety_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "take" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev2)
|--
  “ ((prev2 + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (prev2 + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "take" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev2)
|--
  “ ((prev2 + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (prev2 + (Znth i l 0) )) ”
).

Definition rob_safety_wit_4_split_goal_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "take" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev2)
|--
  “ ((prev2 + (Znth i l 0) ) <= INT_MAX) ”
.

Definition rob_safety_wit_4_split_goal_2 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "take" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev2)
|--
  “ ((INT_MIN) <= (prev2 + (Znth i l 0) )) ”
.

Definition rob_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> (prev2 + (Znth i l 0) ))
  **  ((( &( "prev2" ) )) # Int  |-> prev1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition rob_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> (prev2 + (Znth i l 0) ))
  **  ((( &( "prev2" ) )) # Int  |-> prev1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rob_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition rob_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prev1" ) )) # Int  |-> prev1)
  **  ((( &( "prev2" ) )) # Int  |-> prev1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rob_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums n l )
|--
  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (HouseRobberDPState l 0 0 0 ) ”
  &&  (IntArray.full nums n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (HouseRobberDPState l 0 0 0 ) ”
  &&  emp
).

Definition rob_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (HouseRobberDPState l 0 0 0 )
.

Definition rob_entail_wit_2_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
|--
  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (HouseRobberDPState l (i + 1 ) prev1 (prev2 + (Znth i l 0) ) ) ”
  &&  (IntArray.full nums n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1 ) prev1 (prev2 + (Znth i l 0) ) ) ”
  &&  emp
).

Definition rob_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (HouseRobberDPState l (i + 1 ) prev1 (prev2 + (Znth i l 0) ) )
.

Definition rob_entail_wit_2_2 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
|--
  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (HouseRobberDPState l (i + 1 ) prev1 prev1 ) ”
  &&  (IntArray.full nums n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1 ) prev1 prev1 ) ”
  &&  emp
).

Definition rob_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : ((prev2 + (Znth i l 0) ) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1 )),
  (HouseRobberDPState l (i + 1 ) prev1 prev1 )
.

Definition rob_return_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
|--
  “ (HouseRobberAnswer l prev1 ) ”
  &&  (IntArray.full nums n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  TT && emp 
|--
  “ (HouseRobberAnswer l prev1 ) ”
  &&  emp
).

Definition rob_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (HouseRobberAnswer l prev1 )
.

Definition rob_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (i: Z) (prev1: Z) (prev2: Z)  (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1 )),
  (IntArray.full nums n l )
|--
  “ (i < n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (HouseRobberDPState l i prev2 prev1 ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 n l )
.

Module Type VC_Correct.


Axiom proof_of_rob_safety_wit_1 : rob_safety_wit_1.
Axiom proof_of_rob_safety_wit_2 : rob_safety_wit_2.
Axiom proof_of_rob_safety_wit_3 : rob_safety_wit_3.
Axiom proof_of_rob_safety_wit_4 : rob_safety_wit_4.
Axiom proof_of_rob_safety_wit_5 : rob_safety_wit_5.
Axiom proof_of_rob_safety_wit_6 : rob_safety_wit_6.
Axiom proof_of_rob_safety_wit_7 : rob_safety_wit_7.
Axiom proof_of_rob_safety_wit_8 : rob_safety_wit_8.
Axiom proof_of_rob_entail_wit_1 : rob_entail_wit_1.
Axiom proof_of_rob_entail_wit_2_1 : rob_entail_wit_2_1.
Axiom proof_of_rob_entail_wit_2_2 : rob_entail_wit_2_2.
Axiom proof_of_rob_return_wit_1 : rob_return_wit_1.
Axiom proof_of_rob_partial_solve_wit_1 : rob_partial_solve_wit_1.

End VC_Correct.
