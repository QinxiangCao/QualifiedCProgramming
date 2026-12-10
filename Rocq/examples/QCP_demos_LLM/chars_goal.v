From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module chars_initialize.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i8], void)%ctype :=
  fun F =>
HoareFun ([ * i8; i32; i8], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as m))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as m))) (_ : unit) =>
  ((CharArray.full a n ((@repeat_Z Z) (m) (n)) )))
  F.
End chars_initialize.
End Specs.

Module FnPtrSpec.
Module chars_initialize.
Definition default : Assertion :=
  func_ptr_spec ( &( "chars_initialize" ) ) Specs.chars_initialize.default.
End chars_initialize.
End FnPtrSpec.

(*----- Function chars_initialize -----*)

Definition chars_initialize_safety_wit_1 :=
forall (a: Z) (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Char  |-> m)
  **  (CharArray.undef_full a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition chars_initialize_safety_wit_2 :=
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a (i + 1 ) ((@app Z) (((@repeat_Z Z) (m) (i))) (((@cons Z) (m) ((@nil Z))))) )
  **  (CharArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Char  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition chars_initialize_safety_wit_3 :=
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a (i + 1 ) ((@app Z) (((@repeat_Z Z) (m) (i))) (((@cons Z) (m) ((@nil Z))))) )
  **  (CharArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Char  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition chars_initialize_entail_wit_1 :=
(
forall (a: Z) (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (CharArray.undef_full a n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full a 0 ((@repeat_Z Z) (m) (0)) )
  **  (CharArray.undef_seg a 0 n )
) \/
(
forall (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@repeat_Z Z) (m) (0)) = (@nil Z)) ”
  &&  emp
).

Definition chars_initialize_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (((@repeat_Z Z) (m) (0)) = (@nil Z))
.

Definition chars_initialize_entail_wit_2 :=
(
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a (i + 1 ) ((@app Z) (((@repeat_Z Z) (m) (i))) (((@cons Z) (m) ((@nil Z))))) )
  **  (CharArray.undef_seg a (i + 1 ) n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full a (i + 1 ) ((@repeat_Z Z) (m) ((i + 1 ))) )
  **  (CharArray.undef_seg a (i + 1 ) n )
) \/
(
forall (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (m) (i))) (((@cons Z) (m) ((@nil Z))))) = ((@repeat_Z Z) (m) ((i + 1 )))) ”
  &&  emp
).

Definition chars_initialize_entail_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (((@app Z) (((@repeat_Z Z) (m) (i))) (((@cons Z) (m) ((@nil Z))))) = ((@repeat_Z Z) (m) ((i + 1 ))))
.

Definition chars_initialize_return_wit_1 :=
(
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a i ((@repeat_Z Z) (m) (i)) )
  **  (CharArray.undef_seg a i n )
|--
  (CharArray.full a n ((@repeat_Z Z) (m) (n)) )
) \/
(
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a i ((@repeat_Z Z) (m) (i)) )
|--
  (CharArray.full a n ((@repeat_Z Z) (m) (n)) )
).

Definition chars_initialize_return_wit_1_split_goal_spatial :=
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a i ((@repeat_Z Z) (m) (i)) )
|--
  (CharArray.full a n ((@repeat_Z Z) (m) (n)) )
.

Definition chars_initialize_partial_solve_wit_1 :=
forall (a: Z) (n: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full a i ((@repeat_Z Z) (m) (i)) )
  **  (CharArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg a (i + 1 ) n )
  **  (CharArray.full a i ((@repeat_Z Z) (m) (i)) )
.

Module Type VC_Correct.


Axiom proof_of_chars_initialize_safety_wit_1 : chars_initialize_safety_wit_1.
Axiom proof_of_chars_initialize_safety_wit_2 : chars_initialize_safety_wit_2.
Axiom proof_of_chars_initialize_safety_wit_3 : chars_initialize_safety_wit_3.
Axiom proof_of_chars_initialize_entail_wit_1 : chars_initialize_entail_wit_1.
Axiom proof_of_chars_initialize_entail_wit_2 : chars_initialize_entail_wit_2.
Axiom proof_of_chars_initialize_return_wit_1 : chars_initialize_return_wit_1.
Axiom proof_of_chars_initialize_partial_solve_wit_1 : chars_initialize_partial_solve_wit_1.

End VC_Correct.
