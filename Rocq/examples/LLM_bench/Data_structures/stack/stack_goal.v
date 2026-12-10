From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.stack.stack_lib.
Local Open Scope sac.

Module Specs.
Module build.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as stack), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  (IntArray.full stack n input )))
  (fun '((_ as stack), (_ as n)) (_ : unit) =>
  ((store_stack stack (sll_from_array (input)) n )))
  F.
End build.
Module pop.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (top: Z),
ALL (rest: sll),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as stack), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  (store_stack stack (sll_cons (top) (rest)) n )))
  (fun '((_ as stack), (_ as n)) retval =>
  (“ (retval = top) ”
  &&  (store_stack stack rest (n - 1 ) )
  **  (IntArray.undef_seg stack (n - 1 ) n )))
  F.
End pop.
Module push.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (before: sll),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as stack), ((_ as n), (_ as x))) =>
  (“ (0 <= n) ”
  &&  “ (n < stack_capacity) ”
  &&  (store_stack stack before n )
  **  (IntArray.undef_seg stack n (n + 1 ) )))
  (fun '((_ as stack), ((_ as n), (_ as x))) (_ : unit) =>
  ((store_stack stack (sll_cons (x) (before)) (n + 1 ) )))
  F.
End push.
End Specs.

Module FnPtrSpec.
Module build.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End build.
Module pop.
Definition default : Assertion :=
  func_ptr_spec ( &( "pop" ) ) Specs.pop.default.
End pop.
Module push.
Definition default : Assertion :=
  func_ptr_spec ( &( "push" ) ) Specs.push.default.
End push.
End FnPtrSpec.

(*----- Function push -----*)

Definition push_return_wit_1 :=
(
forall (before: sll) (stack: Z) (n: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < stack_capacity)),
  (((stack + (n * sizeof(INT)))) # Int  |-> x)
  **  (store_stack stack before n )
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1 ) )
) \/
(
forall (before: sll) (stack: Z) (n: Z) (x: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (0 <= n)) (PreH4 : (n < stack_capacity)),
  (((stack + (n * sizeof(INT)))) # Int  |-> x)
  **  (store_stack stack before n )
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1 ) )
).

Definition push_return_wit_1_split_goal_spatial :=
forall (before: sll) (stack: Z) (n: Z) (x: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (0 <= n)) (PreH4 : (n < stack_capacity)),
  (((stack + (n * sizeof(INT)))) # Int  |-> x)
  **  (store_stack stack before n )
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1 ) )
.

Definition push_partial_solve_wit_1 :=
forall (before: sll) (stack: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < stack_capacity)),
  (store_stack stack before n )
  **  (IntArray.undef_seg stack n (n + 1 ) )
|--
  “ (0 <= n) ”
  &&  “ (n < stack_capacity) ”
  &&  (((stack + (n * sizeof(INT)))) # Int  |->_)
  **  (store_stack stack before n )
.

(*----- Function pop -----*)

Definition pop_safety_wit_1 :=
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stack n concrete )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_2 :=
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stack n concrete )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_entail_wit_1 :=
(
forall (top: Z) (rest: sll) (stack: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)),
  (store_stack stack (sll_cons (top) (rest)) n )
|--
  EX (concrete: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (stack_representation (sll_cons (top) (rest)) concrete n ) ”
  &&  (IntArray.full stack n concrete )
) \/
(
forall (top: Z) (rest: sll) (stack: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)),
  (store_stack stack (sll_cons (top) (rest)) n )
|--
  EX (concrete: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (stack_representation (sll_cons (top) (rest)) concrete n ) ”
  &&  (IntArray.full stack n concrete )
).

Definition pop_return_wit_1 :=
(
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  (IntArray.full stack n concrete )
|--
  “ ((Znth (n - 1 ) concrete 0) = top) ”
  &&  (store_stack stack rest (n - 1 ) )
  **  (IntArray.undef_seg stack (n - 1 ) n )
) \/
(
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  (IntArray.full stack n concrete )
|--
  “ ((Znth (n - 1 ) concrete 0) = top) ”
  &&  (store_stack stack rest (n - 1 ) )
  **  (IntArray.undef_seg stack (n - 1 ) n )
).

Definition pop_return_wit_1_split_goal_1 :=
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  (IntArray.full stack n concrete )
|--
  “ ((Znth (n - 1 ) concrete 0) = top) ”
.

Definition pop_return_wit_1_split_goal_spatial :=
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  (IntArray.full stack n concrete )
|--
  (store_stack stack rest (n - 1 ) )
  **  (IntArray.undef_seg stack (n - 1 ) n )
.

Definition pop_partial_solve_wit_1 :=
forall (top: Z) (rest: sll) (stack: Z) (n: Z) (concrete: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n )),
  (IntArray.full stack n concrete )
|--
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (stack_representation (sll_cons (top) (rest)) concrete n ) ”
  &&  (((stack + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) concrete 0))
  **  (IntArray.missing_i stack (n - 1 ) 0 n concrete )
.

(*----- Function build -----*)

Definition build_safety_wit_1 :=
forall (input: (@list Z)) (stack: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= stack_capacity)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stack n input )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_2 :=
forall (input: (@list Z)) (stack: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)),
  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full stack n input )
|--
  “ False ”
.

Definition build_safety_wit_3 :=
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack (sll_cons (x) (prefix)) (i + 1 ) )
  **  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_4 :=
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack (sll_cons (x) (prefix)) (i + 1 ) )
  **  ((( &( "stack" ) )) # Ptr  |-> stack)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_entail_wit_1 :=
forall (input: (@list Z)) (stack: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= stack_capacity)),
  (IntArray.full stack n input )
|--
  (“ (n = 0) ”
  &&  “ (1 = 1) ”
  &&  (IntArray.full stack n input ))
  ||
  (EX (prefix: sll) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix input 1 ) ”
  &&  (store_stack stack prefix 1 )
  **  (IntArray.seg stack 1 n ((@sublist Z) (1) (n) (input)) ))
.

Definition build_entail_wit_2 :=
(
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
  **  (store_stack stack prefix i )
|--
  EX (prefix_2: sll) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0) = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix_2 input i ) ”
  &&  (store_stack stack prefix_2 i )
  **  (IntArray.undef_seg stack i (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
) \/
(
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
  **  (store_stack stack prefix i )
|--
  EX (prefix_2: sll) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0) = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix_2 input i ) ”
  &&  (store_stack stack prefix_2 i )
  **  (IntArray.undef_seg stack i (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
).

Definition build_entail_wit_3 :=
(
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack (sll_cons (x) (prefix)) (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  EX (prefix_2: sll) ,
  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix_2 input (i + 1 ) ) ”
  &&  (store_stack stack prefix_2 (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
) \/
(
forall (input: (@list Z)) (n: Z) (prefix: sll) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  TT && emp 
|--
  EX (prefix_2: sll) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (input))) ”
  &&  “ (BuildStackPrefix (sll_cons ((Znth i input 0)) (prefix)) input (i + 1 ) ) ”
  &&  emp
).

Definition build_return_wit_1 :=
(
forall (input: (@list Z)) (stack: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)),
  (IntArray.full stack n input )
|--
  (store_stack stack (sll_from_array (input)) n )
) \/
(
forall (input: (@list Z)) (stack: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)),
  (IntArray.full stack n input )
|--
  (store_stack stack (sll_from_array (input)) n )
).

Definition build_return_wit_1_split_goal_spatial :=
forall (input: (@list Z)) (stack: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)),
  (IntArray.full stack n input )
|--
  (store_stack stack (sll_from_array (input)) n )
.

Definition build_return_wit_2 :=
(
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack prefix i )
  **  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_stack stack (sll_from_array (input)) n )
) \/
(
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack prefix i )
  **  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_stack stack (sll_from_array (input)) n )
).

Definition build_return_wit_2_split_goal_spatial :=
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack prefix i )
  **  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_stack stack (sll_from_array (input)) n )
.

Definition build_partial_solve_wit_1 :=
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack prefix i )
  **  (IntArray.seg stack i n ((@sublist Z) (i) (n) (input)) )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix input i ) ”
  &&  (((stack + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0))
  **  (IntArray.missing_i stack i i n ((@sublist Z) (i) (n) (input)) )
  **  (store_stack stack prefix i )
.

Definition build_partial_solve_wit_2 :=
forall (input: (@list Z)) (stack: Z) (n: Z) (prefix: sll) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildStackPrefix prefix input i )),
  (store_stack stack prefix i )
  **  (IntArray.undef_seg stack i (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ (0 <= i) ”
  &&  “ (i < stack_capacity) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (x = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildStackPrefix prefix input i ) ”
  &&  (store_stack stack prefix i )
  **  (IntArray.undef_seg stack i (i + 1 ) )
  **  (IntArray.seg stack (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
.

Module Type VC_Correct.


Axiom proof_of_push_return_wit_1 : push_return_wit_1.
Axiom proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1.
Axiom proof_of_pop_safety_wit_1 : pop_safety_wit_1.
Axiom proof_of_pop_safety_wit_2 : pop_safety_wit_2.
Axiom proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Axiom proof_of_pop_return_wit_1 : pop_return_wit_1.
Axiom proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1.
Axiom proof_of_build_safety_wit_1 : build_safety_wit_1.
Axiom proof_of_build_safety_wit_2 : build_safety_wit_2.
Axiom proof_of_build_safety_wit_3 : build_safety_wit_3.
Axiom proof_of_build_safety_wit_4 : build_safety_wit_4.
Axiom proof_of_build_entail_wit_1 : build_entail_wit_1.
Axiom proof_of_build_entail_wit_2 : build_entail_wit_2.
Axiom proof_of_build_entail_wit_3 : build_entail_wit_3.
Axiom proof_of_build_return_wit_1 : build_return_wit_1.
Axiom proof_of_build_return_wit_2 : build_return_wit_2.
Axiom proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1.
Axiom proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2.

End VC_Correct.
