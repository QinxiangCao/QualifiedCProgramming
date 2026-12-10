From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib.
Local Open Scope sac.

(*----- Function clear_big -----*)

Definition clear_big_safety_wit_1 :=
forall (a: Z) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full_shape a 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clear_big_safety_wit_2 :=
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (0 <= t)) (PreH2 : (t <= 40)) (PreH3 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a 40 l )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition clear_big_safety_wit_3 :=
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  (IntArray.full a 40 ((@replace_Znth Z) (t) (0) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition clear_big_safety_wit_4 :=
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  (IntArray.full a 40 ((@replace_Znth Z) (t) (0) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition clear_big_safety_wit_5 :=
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a 40 l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition clear_big_entail_wit_1 :=
(
forall (a: Z) ,
  (IntArray.full_shape a 40 )
|--
  EX (l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 40) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (l)) ) ”
  &&  (IntArray.full a 40 l )
) \/
(
forall (a: Z) ,
  (IntArray.full_shape a 40 )
|--
  EX (l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 40) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (l)) ) ”
  &&  (IntArray.full a 40 l )
).

Definition clear_big_entail_wit_2 :=
(
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  (IntArray.full a 40 ((@replace_Znth Z) (t) (0) (l)) )
|--
  EX (l_2: (@list Z)) ,
  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 40) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (l_2)) ) ”
  &&  (IntArray.full a 40 l_2 )
) \/
(
forall (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (0) (l)))) ) ”
  &&  emp
).

Definition clear_big_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (0) (l)))) )
.

Definition clear_big_return_wit_1 :=
(
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  (IntArray.full a 40 l )
|--
  EX (out: (@list Z)) ,
  “ ((@Forall Z) (Z.eq (0)) out ) ”
  &&  (IntArray.full a 40 out )
) \/
(
forall (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.eq (0)) l ) ”
  &&  emp
).

Definition clear_big_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  ((@Forall Z) (Z.eq (0)) l )
.

Definition clear_big_partial_solve_wit_1 :=
forall (a: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) )),
  (IntArray.full a 40 l )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (l)) ) ”
  &&  (((a + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a t 0 40 l )
.

(*----- Function copy_big -----*)

Definition copy_big_safety_wit_1 :=
forall (input: (@list Z)) (old: (@list Z)) (dst: Z) (src: Z) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (IntArray.full dst 40 old )
  **  (IntArray.full src 40 input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_big_safety_wit_2 :=
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (0 <= t)) (PreH2 : (t <= 40)) (PreH3 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full dst 40 l )
  **  (IntArray.full src 40 input )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition copy_big_safety_wit_3 :=
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full dst 40 ((@replace_Znth Z) (t) ((Znth t input 0)) (l)) )
  **  (IntArray.full src 40 input )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition copy_big_safety_wit_4 :=
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full dst 40 ((@replace_Znth Z) (t) ((Znth t input 0)) (l)) )
  **  (IntArray.full src 40 input )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition copy_big_entail_wit_1 :=
(
forall (input: (@list Z)) (old: (@list Z)) (dst: Z) (src: Z) ,
  (IntArray.full dst 40 old )
  **  (IntArray.full src 40 input )
|--
  EX (l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 40) ”
  &&  “ (((@sublist Z) (0) (0) (l)) = ((@sublist Z) (0) (0) (input))) ”
  &&  (IntArray.full dst 40 l )
  **  (IntArray.full src 40 input )
) \/
(
forall (input: (@list Z)) (old: (@list Z)) ,
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (old)) = ((@sublist Z) (0) (0) (input))) ”
  &&  emp
).

Definition copy_big_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (old: (@list Z)) ,
  (((@sublist Z) (0) (0) (old)) = ((@sublist Z) (0) (0) (input)))
.

Definition copy_big_entail_wit_2 :=
(
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full dst 40 ((@replace_Znth Z) (t) ((Znth t input 0)) (l)) )
  **  (IntArray.full src 40 input )
|--
  EX (l_2: (@list Z)) ,
  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 40) ”
  &&  “ (((@sublist Z) (0) ((t + 1 )) (l_2)) = ((@sublist Z) (0) ((t + 1 )) (input))) ”
  &&  (IntArray.full dst 40 l_2 )
  **  (IntArray.full src 40 input )
) \/
(
forall (input: (@list Z)) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) ((Znth t input 0)) (l)))) = ((@sublist Z) (0) ((t + 1 )) (input))) ”
  &&  emp
).

Definition copy_big_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) ((Znth t input 0)) (l)))) = ((@sublist Z) (0) ((t + 1 )) (input)))
.

Definition copy_big_return_wit_1 :=
(
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full dst 40 l )
  **  (IntArray.full src 40 input )
|--
  (IntArray.full dst 40 input )
  **  (IntArray.full src 40 input )
) \/
(
forall (input: (@list Z)) (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  TT && emp 
|--
  “ (l = input) ”
  &&  emp
).

Definition copy_big_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (l: (@list Z)) (t: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (l = input)
.

Definition copy_big_partial_solve_wit_1 :=
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full dst 40 l )
  **  (IntArray.full src 40 input )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input))) ”
  &&  (((src + (t * sizeof(INT)))) # Int  |-> (Znth t input 0))
  **  (IntArray.missing_i src t 0 40 input )
  **  (IntArray.full dst 40 l )
.

Definition copy_big_partial_solve_wit_2 :=
forall (input: (@list Z)) (dst: Z) (src: Z) (l: (@list Z)) (t: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input)))),
  (IntArray.full src 40 input )
  **  (IntArray.full dst 40 l )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ (((@sublist Z) (0) (t) (l)) = ((@sublist Z) (0) (t) (input))) ”
  &&  (((dst + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dst t 0 40 l )
  **  (IntArray.full src 40 input )
.

(*----- Function append_product -----*)

Definition append_product_safety_wit_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray.full value 40 input )
  **  (IntArray.full factor 40 fac )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_product_safety_wit_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> 0)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray.full value 40 input )
  **  (IntArray.full factor 40 fac )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_product_safety_wit_3 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (0 <= t)) (PreH2 : (t <= 40)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 18)) (PreH7 : (((@Zlength Z) (input)) = 40)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (9)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (9)) l )) (PreH12 : ((@Forall Z) (Z.le (0)) fac )) (PreH13 : ((@Forall Z) (Z.ge (9)) fac )) (PreH14 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH15 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition append_product_safety_wit_4 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry )) ”
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry )) ”
).

Definition append_product_safety_wit_4_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) <= INT_MAX) ”
.

Definition append_product_safety_wit_4_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry )) ”
.

Definition append_product_safety_wit_5 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) )) ”
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) )) ”
).

Definition append_product_safety_wit_5_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) <= INT_MAX) ”
.

Definition append_product_safety_wit_5_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= ((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) )) ”
.

Definition append_product_safety_wit_6 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((digit * (Znth t fac 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digit * (Znth t fac 0) )) ”
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((digit * (Znth t fac 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digit * (Znth t fac 0) )) ”
).

Definition append_product_safety_wit_6_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((digit * (Znth t fac 0) ) <= INT_MAX) ”
.

Definition append_product_safety_wit_6_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (digit * (Znth t fac 0) )) ”
.

Definition append_product_safety_wit_7 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full factor 40 fac )
|--
  “ ((10 * (Znth t l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (10 * (Znth t l 0) )) ”
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full factor 40 fac )
|--
  “ ((10 * (Znth t l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (10 * (Znth t l 0) )) ”
).

Definition append_product_safety_wit_7_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full factor 40 fac )
|--
  “ ((10 * (Znth t l 0) ) <= INT_MAX) ”
.

Definition append_product_safety_wit_7_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full factor 40 fac )
|--
  “ ((INT_MIN) <= (10 * (Znth t l 0) )) ”
.

Definition append_product_safety_wit_8 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition append_product_safety_wit_9 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |-> (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ))
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition append_product_safety_wit_10 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
  **  ((( &( "v" ) )) # Int  |-> (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ))
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition append_product_safety_wit_11 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
  **  (IntArray.full factor 40 fac )
  **  ((( &( "v" ) )) # Int  |-> (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ))
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition append_product_safety_wit_12 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
  **  (IntArray.full factor 40 fac )
  **  ((( &( "v" ) )) # Int  |-> (((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ))
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition append_product_safety_wit_13 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
  **  (IntArray.full factor 40 fac )
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ))
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition append_product_safety_wit_14 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
  **  (IntArray.full factor 40 fac )
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "carry" ) )) # Int  |-> ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_product_entail_wit_1 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  (IntArray.full value 40 input )
  **  (IntArray.full factor 40 fac )
|--
  EX (l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 40) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 18) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  “ (((@sublist Z) (0) (40) (l)) = ((@sublist Z) (0) (40) (input))) ”
  &&  “ (((BigValue (((@sublist Z) (0) (0) (l)))) + (0 * (Z.pow (10) (0)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (0) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (0) (fac)))) ) )) ”
  &&  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  TT && emp 
|--
  “ (((BigValue (((@sublist Z) (0) (0) (input)))) + (0 * (Z.pow (10) (0)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (0) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (0) (fac)))) ) )) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  emp
).

Definition append_product_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  (((BigValue (((@sublist Z) (0) (0) (input)))) + (0 * (Z.pow (10) (0)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (0) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (0) (fac)))) ) ))
.

Definition append_product_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (9)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) fac )) (PreH6 : ((@Forall Z) (Z.ge (9)) fac )),
  (((@Zlength Z) (input)) = 40)
.

Definition append_product_entail_wit_2 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
  **  (IntArray.full factor 40 fac )
|--
  EX (l_2: (@list Z)) ,
  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 40) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 )) ”
  &&  “ (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) <= 18) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) l_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (l_2)) = ((@sublist Z) ((t + 1 )) (40) (input))) ”
  &&  “ (((BigValue (((@sublist Z) (0) ((t + 1 )) (l_2)))) + (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) * (Z.pow (10) ((t + 1 ))) ) ) = ((10 * (BigValue (((@sublist Z) (0) ((t + 1 )) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) ((t + 1 )) (fac)))) ) )) ”
  &&  (IntArray.full value 40 l_2 )
  **  (IntArray.full factor 40 fac )
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  TT && emp 
|--
  “ (((BigValue (((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)))))) + (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) * (Z.pow (10) ((t + 1 ))) ) ) = ((10 * (BigValue (((@sublist Z) (0) ((t + 1 )) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) ((t + 1 )) (fac)))) ) )) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)))) = ((@sublist Z) ((t + 1 )) (40) (input))) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) ) ”
  &&  “ (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) <= 18) ”
  &&  “ (0 <= ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 )) ”
  &&  emp
).

Definition append_product_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (((BigValue (((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)))))) + (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) * (Z.pow (10) ((t + 1 ))) ) ) = ((10 * (BigValue (((@sublist Z) (0) ((t + 1 )) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) ((t + 1 )) (fac)))) ) ))
.

Definition append_product_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (((@sublist Z) ((t + 1 )) (40) (((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)))) = ((@sublist Z) ((t + 1 )) (40) (input)))
.

Definition append_product_entail_wit_2_split_goal_3 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  ((@Forall Z) (Z.ge (9)) ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
.

Definition append_product_entail_wit_2_split_goal_4 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (t) (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) % ( 10 ) )) (l)) )
.

Definition append_product_entail_wit_2_split_goal_5 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ) <= 18)
.

Definition append_product_entail_wit_2_split_goal_6 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (0 <= ((((10 * (Znth t l 0) ) + (digit * (Znth t fac 0) ) ) + carry ) ÷ 10 ))
.

Definition append_product_return_wit_1 :=
(
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
|--
  EX (out: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) out ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) out ) ”
  &&  “ ((BigValue (out)) = (((10 * (BigValue (input)) ) + (digit * (BigValue (fac)) ) ) % ( (Z.pow (10) (40)) ) )) ”
  &&  (IntArray.full value 40 out )
  **  (IntArray.full factor 40 fac )
) \/
(
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  TT && emp 
|--
  “ ((BigValue (l)) = (((10 * (BigValue (input)) ) + (digit * (BigValue (fac)) ) ) % ( (Z.pow (10) (40)) ) )) ”
  &&  emp
).

Definition append_product_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t >= 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  ((BigValue (l)) = (((10 * (BigValue (input)) ) + (digit * (BigValue (fac)) ) ) % ( (Z.pow (10) (40)) ) ))
.

Definition append_product_partial_solve_wit_1 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 18) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  “ (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input))) ”
  &&  “ (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) )) ”
  &&  (((value + (t * sizeof(INT)))) # Int  |-> (Znth t l 0))
  **  (IntArray.missing_i value t 0 40 l )
  **  (IntArray.full factor 40 fac )
.

Definition append_product_partial_solve_wit_2 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full value 40 l )
  **  (IntArray.full factor 40 fac )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 18) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  “ (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input))) ”
  &&  “ (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) )) ”
  &&  (((factor + (t * sizeof(INT)))) # Int  |-> (Znth t fac 0))
  **  (IntArray.missing_i factor t 0 40 fac )
  **  (IntArray.full value 40 l )
.

Definition append_product_partial_solve_wit_3 :=
forall (input: (@list Z)) (fac: (@list Z)) (value: Z) (factor: Z) (digit: Z) (l: (@list Z)) (t: Z) (carry: Z)  (PreH1 : (t < 40)) (PreH2 : (0 <= t)) (PreH3 : (t <= 40)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Z) (input)) = 40)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (9)) l )) (PreH13 : ((@Forall Z) (Z.le (0)) fac )) (PreH14 : ((@Forall Z) (Z.ge (9)) fac )) (PreH15 : (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) ))),
  (IntArray.full factor 40 fac )
  **  (IntArray.full value 40 l )
|--
  “ (t < 40) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 40) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 18) ”
  &&  “ (((@Zlength Z) (input)) = 40) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  “ (((@sublist Z) (t) (40) (l)) = ((@sublist Z) (t) (40) (input))) ”
  &&  “ (((BigValue (((@sublist Z) (0) (t) (l)))) + (carry * (Z.pow (10) (t)) ) ) = ((10 * (BigValue (((@sublist Z) (0) (t) (input)))) ) + (digit * (BigValue (((@sublist Z) (0) (t) (fac)))) ) )) ”
  &&  (((value + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i value t 0 40 l )
  **  (IntArray.full factor 40 fac )
.

(*----- Function greater_big -----*)

Definition greater_big_safety_wit_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) la )) (PreH2 : ((@Forall Z) (Z.ge (9)) la )) (PreH3 : ((@Forall Z) (Z.le (0)) lb )) (PreH4 : ((@Forall Z) (Z.ge (9)) lb )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (39 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 39) ”
.

Definition greater_big_safety_wit_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((-1) <= t)) (PreH2 : (t <= 39)) (PreH3 : ((@Forall Z) (Z.le (0)) la )) (PreH4 : ((@Forall Z) (Z.ge (9)) la )) (PreH5 : ((@Forall Z) (Z.le (0)) lb )) (PreH6 : ((@Forall Z) (Z.ge (9)) lb )) (PreH7 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition greater_big_safety_wit_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) > (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition greater_big_safety_wit_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) < (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition greater_big_safety_wit_5 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) >= (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t - 1 )) ”
.

Definition greater_big_safety_wit_6 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) >= (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition greater_big_safety_wit_7 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : (t < 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition greater_big_entail_wit_1 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) la )) (PreH2 : ((@Forall Z) (Z.ge (9)) la )) (PreH3 : ((@Forall Z) (Z.le (0)) lb )) (PreH4 : ((@Forall Z) (Z.ge (9)) lb )),
  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ ((-1) <= 39) ”
  &&  “ (39 <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) ((39 + 1 )) (40) (la)) = ((@sublist Z) ((39 + 1 )) (40) (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
) \/
(
forall (la: (@list Z)) (lb: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) la )) (PreH2 : ((@Forall Z) (Z.ge (9)) la )) (PreH3 : ((@Forall Z) (Z.le (0)) lb )) (PreH4 : ((@Forall Z) (Z.ge (9)) lb )),
  TT && emp 
|--
  “ (((@sublist Z) ((39 + 1 )) (40) (la)) = ((@sublist Z) ((39 + 1 )) (40) (lb))) ”
  &&  emp
).

Definition greater_big_entail_wit_1_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) la )) (PreH2 : ((@Forall Z) (Z.ge (9)) la )) (PreH3 : ((@Forall Z) (Z.le (0)) lb )) (PreH4 : ((@Forall Z) (Z.ge (9)) lb )),
  (((@sublist Z) ((39 + 1 )) (40) (la)) = ((@sublist Z) ((39 + 1 )) (40) (lb)))
.

Definition greater_big_entail_wit_2 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) >= (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
|--
  “ ((-1) <= (t - 1 )) ”
  &&  “ ((t - 1 ) <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) (((t - 1 ) + 1 )) (40) (la)) = ((@sublist Z) (((t - 1 ) + 1 )) (40) (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) >= (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  TT && emp 
|--
  “ (((@sublist Z) (((t - 1 ) + 1 )) (40) (la)) = ((@sublist Z) (((t - 1 ) + 1 )) (40) (lb))) ”
  &&  emp
).

Definition greater_big_entail_wit_2_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) >= (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (((@sublist Z) (((t - 1 ) + 1 )) (40) (la)) = ((@sublist Z) (((t - 1 ) + 1 )) (40) (lb)))
.

Definition greater_big_return_wit_1 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : (t < 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (0 = 0) ”
  &&  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : (t < 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  TT && emp 
|--
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  emp
).

Definition greater_big_return_wit_1_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : (t < 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  ((BigValue (la)) <= (BigValue (lb)))
.

Definition greater_big_return_wit_2 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) < (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
|--
  “ (0 = 0) ”
  &&  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) < (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  TT && emp 
|--
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  emp
).

Definition greater_big_return_wit_2_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) < (Znth t lb 0))) (PreH2 : ((Znth t la 0) <= (Znth t lb 0))) (PreH3 : (t >= 0)) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Z) (Z.le (0)) la )) (PreH7 : ((@Forall Z) (Z.ge (9)) la )) (PreH8 : ((@Forall Z) (Z.le (0)) lb )) (PreH9 : ((@Forall Z) (Z.ge (9)) lb )) (PreH10 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  ((BigValue (la)) <= (BigValue (lb)))
.

Definition greater_big_return_wit_3 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) > (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
|--
  “ (1 = 1) ”
  &&  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) > (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  TT && emp 
|--
  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  emp
).

Definition greater_big_return_wit_3_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (t: Z)  (PreH1 : ((Znth t la 0) > (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  ((BigValue (la)) > (BigValue (lb)))
.

Definition greater_big_partial_solve_wit_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : (t >= 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (t >= 0) ”
  &&  “ ((-1) <= t) ”
  &&  “ (t <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb))) ”
  &&  (((a + (t * sizeof(INT)))) # Int  |-> (Znth t la 0))
  **  (IntArray.missing_i a t 0 40 la )
  **  (IntArray.full b 40 lb )
.

Definition greater_big_partial_solve_wit_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : (t >= 0)) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Z) (Z.le (0)) la )) (PreH5 : ((@Forall Z) (Z.ge (9)) la )) (PreH6 : ((@Forall Z) (Z.le (0)) lb )) (PreH7 : ((@Forall Z) (Z.ge (9)) lb )) (PreH8 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ (t >= 0) ”
  &&  “ ((-1) <= t) ”
  &&  “ (t <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb))) ”
  &&  (((b + (t * sizeof(INT)))) # Int  |-> (Znth t lb 0))
  **  (IntArray.missing_i b t 0 40 lb )
  **  (IntArray.full a 40 la )
.

Definition greater_big_partial_solve_wit_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) <= (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full b 40 lb )
  **  (IntArray.full a 40 la )
|--
  “ ((Znth t la 0) <= (Znth t lb 0)) ”
  &&  “ (t >= 0) ”
  &&  “ ((-1) <= t) ”
  &&  “ (t <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb))) ”
  &&  (((a + (t * sizeof(INT)))) # Int  |-> (Znth t la 0))
  **  (IntArray.missing_i a t 0 40 la )
  **  (IntArray.full b 40 lb )
.

Definition greater_big_partial_solve_wit_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (b: Z) (t: Z)  (PreH1 : ((Znth t la 0) <= (Znth t lb 0))) (PreH2 : (t >= 0)) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Z) (Z.le (0)) la )) (PreH6 : ((@Forall Z) (Z.ge (9)) la )) (PreH7 : ((@Forall Z) (Z.le (0)) lb )) (PreH8 : ((@Forall Z) (Z.ge (9)) lb )) (PreH9 : (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb)))),
  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )
|--
  “ ((Znth t la 0) <= (Znth t lb 0)) ”
  &&  “ (t >= 0) ”
  &&  “ ((-1) <= t) ”
  &&  “ (t <= 39) ”
  &&  “ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  “ (((@sublist Z) ((t + 1 )) (40) (la)) = ((@sublist Z) ((t + 1 )) (40) (lb))) ”
  &&  (((b + (t * sizeof(INT)))) # Int  |-> (Znth t lb 0))
  **  (IntArray.missing_i b t 0 40 lb )
  **  (IntArray.full a 40 la )
.

(*----- Function P1018 -----*)

Definition P1018_safety_wit_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1018_safety_wit_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (0 <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((8 * 41 ) * 40 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((8 * 41 ) * 40 )) ”
.

Definition P1018_safety_wit_3 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (0 <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((8 * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * 41 )) ”
.

Definition P1018_safety_wit_4 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (0 <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition P1018_safety_wit_5 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (0 <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition P1018_safety_wit_6 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (0 <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition P1018_safety_wit_7 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full dp 13120 ((@replace_Znth Z) (t) (0) (table)) )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition P1018_safety_wit_8 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full dp 13120 ((@replace_Znth Z) (t) (0) (table)) )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_9 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1018_safety_wit_10 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1018_safety_wit_11 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_12 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((( &( "pieces" ) )) # Int  |->_)
  **  (IntArray.full dp 13120 ((@replace_Znth Z) (0) (1) (table)) )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_13 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (1 <= pieces)) (PreH7 : (pieces <= (k + 2 ))) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (9)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) table )) (PreH11 : ((@Forall Z) (Z.ge (9)) table )) (PreH12 : (ProductTableProgress input table n pieces 0 )) (PreH13 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition P1018_safety_wit_14 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (1 <= pieces)) (PreH7 : (pieces <= (k + 2 ))) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (9)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) table )) (PreH11 : ((@Forall Z) (Z.ge (9)) table )) (PreH12 : (ProductTableProgress input table n pieces 0 )) (PreH13 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_15 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "best" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((((pieces * 41 ) + endpoint ) * 40 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((pieces * 41 ) + endpoint ) * 40 )) ”
.

Definition P1018_safety_wit_16 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "best" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((pieces * 41 ) + endpoint ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pieces * 41 ) + endpoint )) ”
.

Definition P1018_safety_wit_17 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "best" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((pieces * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pieces * 41 )) ”
.

Definition P1018_safety_wit_18 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "best" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition P1018_safety_wit_19 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "best" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition P1018_safety_wit_20 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "cut" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Ptr  |-> (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((pieces - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pieces - 1 )) ”
.

Definition P1018_safety_wit_21 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "cut" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Ptr  |-> (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_22 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((((pieces - 1 ) * 41 ) + cut ) * 40 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((pieces - 1 ) * 41 ) + cut ) * 40 )) ”
.

Definition P1018_safety_wit_23 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((((pieces - 1 ) * 41 ) + cut ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((pieces - 1 ) * 41 ) + cut )) ”
.

Definition P1018_safety_wit_24 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((pieces - 1 ) * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pieces - 1 ) * 41 )) ”
.

Definition P1018_safety_wit_25 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((pieces - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pieces - 1 )) ”
.

Definition P1018_safety_wit_26 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_27 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition P1018_safety_wit_28 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "factor" ) )) # Ptr  |->_)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition P1018_safety_wit_29 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) out )) (PreH2 : ((@Forall Z) (Z.ge (9)) out )) (PreH3 : ((BigValue (out)) = (((10 * (BigValue (acc)) ) + ((Znth s input 0) * (BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) ) ) % ( (Z.pow (10) (40)) ) ))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1 ))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1 ) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Z) (Z.le (0)) input )) (PreH21 : ((@Forall Z) (Z.ge (9)) input )) (PreH22 : ((@Forall Z) (Z.le (0)) table )) (PreH23 : ((@Forall Z) (Z.ge (9)) table )) (PreH24 : ((@Forall Z) (Z.le (0)) acc )) (PreH25 : ((@Forall Z) (Z.ge (9)) acc )) (PreH26 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH28 : (ProductTableProgress input table n pieces endpoint )) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full candidate 40 out )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition P1018_safety_wit_30 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) out )) (PreH2 : ((@Forall Z) (Z.ge (9)) out )) (PreH3 : ((BigValue (out)) = (((10 * (BigValue (acc)) ) + ((Znth s input 0) * (BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) ) ) % ( (Z.pow (10) (40)) ) ))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1 ))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1 ) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Z) (Z.le (0)) input )) (PreH21 : ((@Forall Z) (Z.ge (9)) input )) (PreH22 : ((@Forall Z) (Z.le (0)) table )) (PreH23 : ((@Forall Z) (Z.ge (9)) table )) (PreH24 : ((@Forall Z) (Z.le (0)) acc )) (PreH25 : ((@Forall Z) (Z.ge (9)) acc )) (PreH26 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH28 : (ProductTableProgress input table n pieces endpoint )) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full candidate 40 out )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_31 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ False ”
.

Definition P1018_safety_wit_32 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ False ”
.

Definition P1018_safety_wit_33 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full best 40 acc )
  **  (IntArray.full candidate 40 acc )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((cut + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cut + 1 )) ”
.

Definition P1018_safety_wit_34 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full best 40 acc )
  **  (IntArray.full candidate 40 acc )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_35 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((cut + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cut + 1 )) ”
.

Definition P1018_safety_wit_36 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_37 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((endpoint + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (endpoint + 1 )) ”
.

Definition P1018_safety_wit_38 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_39 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((pieces + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pieces + 1 )) ”
.

Definition P1018_safety_wit_40 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_41 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((((k + 1 ) * 41 ) + n ) * 40 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((k + 1 ) * 41 ) + n ) * 40 )) ”
.

Definition P1018_safety_wit_42 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((((k + 1 ) * 41 ) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k + 1 ) * 41 ) + n )) ”
.

Definition P1018_safety_wit_43 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (((k + 1 ) * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k + 1 ) * 41 )) ”
.

Definition P1018_safety_wit_44 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition P1018_safety_wit_45 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1018_safety_wit_46 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition P1018_safety_wit_47 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (40 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 40) ”
.

Definition P1018_entail_wit_1 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full digits n input )
  **  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 13120) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z)  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) input )) (PreH7 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
|--
  EX (table: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 13120) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
).

Definition P1018_entail_wit_2 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full dp 13120 ((@replace_Znth Z) (t) (0) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 13120) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (table_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (0) (table)))) ) ”
  &&  emp
).

Definition P1018_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((t + 1 )) (((@replace_Znth Z) (t) (0) (table)))) )
.

Definition P1018_entail_wit_3 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full dp 13120 ((@replace_Znth Z) (0) (1) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n 1 0 ) ”
  &&  “ ((1 <= (k + 1 )) -> ((BigValue (((@sublist Z) (((1 * 41 ) * 40 )) ((((1 * 41 ) * 40 ) + 40 )) (table_2)))) = 0)) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  TT && emp 
|--
  “ ((1 <= (k + 1 )) -> ((BigValue (((@sublist Z) (((1 * 41 ) * 40 )) ((((1 * 41 ) * 40 ) + 40 )) (((@replace_Znth Z) (0) (1) (table)))))) = 0)) ”
  &&  “ (ProductTableProgress input ((@replace_Znth Z) (0) (1) (table)) n 1 0 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@replace_Znth Z) (0) (1) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (0) (1) (table)) ) ”
  &&  emp
).

Definition P1018_entail_wit_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((1 <= (k + 1 )) -> ((BigValue (((@sublist Z) (((1 * 41 ) * 40 )) ((((1 * 41 ) * 40 ) + 40 )) (((@replace_Znth Z) (0) (1) (table)))))) = 0))
.

Definition P1018_entail_wit_3_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (ProductTableProgress input ((@replace_Znth Z) (0) (1) (table)) n 1 0 )
.

Definition P1018_entail_wit_3_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((@Forall Z) (Z.ge (9)) ((@replace_Znth Z) (0) (1) (table)) )
.

Definition P1018_entail_wit_3_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (0) (1) (table)) )
.

Definition P1018_entail_wit_4 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces <= (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= pieces) ”
  &&  “ (pieces <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces pieces ) ”
  &&  “ ((pieces <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + pieces ) * 40 )) (((((pieces * 41 ) + pieces ) * 40 ) + 40 )) (table_2)))) = 0)) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces <= (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  TT && emp 
|--
  “ ((pieces <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + pieces ) * 40 )) (((((pieces * 41 ) + pieces ) * 40 ) + 40 )) (table)))) = 0)) ”
  &&  “ (ProductTableProgress input table n pieces pieces ) ”
  &&  emp
).

Definition P1018_entail_wit_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces <= (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  ((pieces <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + pieces ) * 40 )) (((((pieces * 41 ) + pieces ) * 40 ) + 40 )) (table)))) = 0))
.

Definition P1018_entail_wit_4_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces <= (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  (ProductTableProgress input table n pieces pieces )
.

Definition P1018_entail_wit_5 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ ((dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= (pieces - 1 )) ”
  &&  “ ((pieces - 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint (pieces - 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  TT && emp 
|--
  “ (CutMaximum input table pieces endpoint (pieces - 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  emp
).

Definition P1018_entail_wit_5_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  (CutMaximum input table pieces endpoint (pieces - 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )
.

Definition P1018_entail_wit_6 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.eq (0)) out )) (PreH2 : (cut < endpoint)) (PreH3 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut <= endpoint)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.ge (9)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) table )) (PreH18 : ((@Forall Z) (Z.ge (9)) table )) (PreH19 : (ProductTableProgress input table n pieces endpoint )) (PreH20 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full candidate 40 out )
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z))  (acc: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ ((dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))) = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ (cut <= cut) ”
  &&  “ (cut <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)))) * (DecimalSlice (input) (cut) (cut)) )) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table_2)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.eq (0)) out )) (PreH2 : (cut < endpoint)) (PreH3 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut <= endpoint)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.ge (9)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) table )) (PreH18 : ((@Forall Z) (Z.ge (9)) table )) (PreH19 : (ProductTableProgress input table n pieces endpoint )) (PreH20 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full dp 13120 table )
|--
  EX (table_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ (cut <= cut) ”
  &&  “ (cut <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) out ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) out ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  “ ((BigValue (out)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)))) * (DecimalSlice (input) (cut) (cut)) )) ”
  &&  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table_2)) )
).

Definition P1018_entail_wit_7 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) out )) (PreH2 : ((@Forall Z) (Z.ge (9)) out )) (PreH3 : ((BigValue (out)) = (((10 * (BigValue (acc)) ) + ((Znth s input 0) * (BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) ) ) % ( (Z.pow (10) (40)) ) ))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1 ))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1 ) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Z) (Z.le (0)) input )) (PreH21 : ((@Forall Z) (Z.ge (9)) input )) (PreH22 : ((@Forall Z) (Z.le (0)) table )) (PreH23 : ((@Forall Z) (Z.ge (9)) table )) (PreH24 : ((@Forall Z) (Z.le (0)) acc )) (PreH25 : ((@Forall Z) (Z.ge (9)) acc )) (PreH26 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH28 : (ProductTableProgress input table n pieces endpoint )) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full candidate 40 out )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z))  (acc_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ (cut <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  “ ((BigValue (acc_2)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)))) * (DecimalSlice (input) (cut) ((s + 1 ))) )) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table_2)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table_2)) )
  **  (IntArray.full candidate 40 acc_2 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) out )) (PreH2 : ((@Forall Z) (Z.ge (9)) out )) (PreH3 : ((BigValue (out)) = (((10 * (BigValue (acc)) ) + ((Znth s input 0) * (BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) ) ) % ( (Z.pow (10) (40)) ) ))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1 ))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1 ) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Z) (Z.le (0)) input )) (PreH21 : ((@Forall Z) (Z.ge (9)) input )) (PreH22 : ((@Forall Z) (Z.le (0)) table )) (PreH23 : ((@Forall Z) (Z.ge (9)) table )) (PreH24 : ((@Forall Z) (Z.le (0)) acc )) (PreH25 : ((@Forall Z) (Z.ge (9)) acc )) (PreH26 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH28 : (ProductTableProgress input table n pieces endpoint )) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  TT && emp 
|--
  “ ((BigValue (out)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) ((s + 1 ))) )) ”
  &&  emp
).

Definition P1018_entail_wit_7_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z) (out: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) out )) (PreH2 : ((@Forall Z) (Z.ge (9)) out )) (PreH3 : ((BigValue (out)) = (((10 * (BigValue (acc)) ) + ((Znth s input 0) * (BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) ) ) % ( (Z.pow (10) (40)) ) ))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1 ))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1 ) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Z) (Z.le (0)) input )) (PreH21 : ((@Forall Z) (Z.ge (9)) input )) (PreH22 : ((@Forall Z) (Z.le (0)) table )) (PreH23 : ((@Forall Z) (Z.ge (9)) table )) (PreH24 : ((@Forall Z) (Z.le (0)) acc )) (PreH25 : ((@Forall Z) (Z.ge (9)) acc )) (PreH26 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH28 : (ProductTableProgress input table n pieces endpoint )) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  ((BigValue (out)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) ((s + 1 ))) ))
.

Definition P1018_entail_wit_8 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.ge (9)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) table )) (PreH20 : ((@Forall Z) (Z.ge (9)) table )) (PreH21 : ((@Forall Z) (Z.le (0)) acc )) (PreH22 : ((@Forall Z) (Z.ge (9)) acc )) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH25 : (ProductTableProgress input table n pieces endpoint )) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z))  (acc_2: (@list Z)) ,
  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  “ ((BigValue (acc_2)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table_2)) )
  **  (IntArray.full candidate 40 acc_2 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.ge (9)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) table )) (PreH20 : ((@Forall Z) (Z.ge (9)) table )) (PreH21 : ((@Forall Z) (Z.le (0)) acc )) (PreH22 : ((@Forall Z) (Z.ge (9)) acc )) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH25 : (ProductTableProgress input table n pieces endpoint )) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
|--
  EX (table_2: (@list Z)) ,
  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table_2)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table_2)) )
).

Definition P1018_entail_wit_9_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (retval = 0) ”
  &&  “ ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table))))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_entail_wit_9_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (retval = 0) ”
  &&  “ ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table))))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_entail_wit_10_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (retval = 1) ”
  &&  “ ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table))))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_entail_wit_10_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (retval = 1) ”
  &&  “ ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table))))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_entail_wit_11_1 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full best 40 acc )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= (cut + 1 )) ”
  &&  “ ((cut + 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint (cut + 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full best 40 acc )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
|--
  EX (table_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= (cut + 1 )) ”
  &&  “ ((cut + 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint (cut + 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
).

Definition P1018_entail_wit_11_2 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= (cut + 1 )) ”
  &&  “ ((cut + 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint (cut + 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval = 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
|--
  EX (table_2: (@list Z)) ,
  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= (cut + 1 )) ”
  &&  “ ((cut + 1 ) <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces endpoint ) ”
  &&  “ (CutMaximum input table_2 pieces endpoint (cut + 1 ) (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
).

Definition P1018_entail_wit_12 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= (endpoint + 1 )) ”
  &&  “ ((endpoint + 1 ) <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n pieces (endpoint + 1 ) ) ”
  &&  “ (((endpoint + 1 ) <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + (endpoint + 1 ) ) * 40 )) (((((pieces * 41 ) + (endpoint + 1 ) ) * 40 ) + 40 )) (table_2)))) = 0)) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  TT && emp 
|--
  “ (((endpoint + 1 ) <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + (endpoint + 1 ) ) * 40 )) (((((pieces * 41 ) + (endpoint + 1 ) ) * 40 ) + 40 )) (table)))) = 0)) ”
  &&  “ (ProductTableProgress input table n pieces (endpoint + 1 ) ) ”
  &&  emp
).

Definition P1018_entail_wit_12_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (((endpoint + 1 ) <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + (endpoint + 1 ) ) * 40 )) (((((pieces * 41 ) + (endpoint + 1 ) ) * 40 ) + 40 )) (table)))) = 0))
.

Definition P1018_entail_wit_12_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (ProductTableProgress input table n pieces (endpoint + 1 ) )
.

Definition P1018_entail_wit_13 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= (pieces + 1 )) ”
  &&  “ ((pieces + 1 ) <= (k + 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (ProductTableProgress input table_2 n (pieces + 1 ) 0 ) ”
  &&  “ (((pieces + 1 ) <= (k + 1 )) -> ((BigValue (((@sublist Z) ((((pieces + 1 ) * 41 ) * 40 )) (((((pieces + 1 ) * 41 ) * 40 ) + 40 )) (table_2)))) = 0)) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table_2 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  TT && emp 
|--
  “ (((pieces + 1 ) <= (k + 1 )) -> ((BigValue (((@sublist Z) ((((pieces + 1 ) * 41 ) * 40 )) (((((pieces + 1 ) * 41 ) * 40 ) + 40 )) (table)))) = 0)) ”
  &&  “ (ProductTableProgress input table n (pieces + 1 ) 0 ) ”
  &&  emp
).

Definition P1018_entail_wit_13_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  (((pieces + 1 ) <= (k + 1 )) -> ((BigValue (((@sublist Z) ((((pieces + 1 ) * 41 ) * 40 )) (((((pieces + 1 ) * 41 ) * 40 ) + 40 )) (table)))) = 0))
.

Definition P1018_entail_wit_13_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (k: Z) (table: (@list Z)) (pieces: Z) (endpoint: Z)  (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1 ))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1 ))) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.ge (9)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) table )) (PreH14 : ((@Forall Z) (Z.ge (9)) table )) (PreH15 : (ProductTableProgress input table n pieces endpoint )) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) = 0))),
  (ProductTableProgress input table n (pieces + 1 ) 0 )
.

Definition P1018_entail_wit_14 :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces > (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table_2)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z)) (pieces: Z)  (PreH1 : (pieces > (k + 1 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2 ))) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (9)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) table )) (PreH12 : ((@Forall Z) (Z.ge (9)) table )) (PreH13 : (ProductTableProgress input table n pieces 0 )) (PreH14 : ((pieces <= (k + 1 )) -> ((BigValue (((@sublist Z) (((pieces * 41 ) * 40 )) ((((pieces * 41 ) * 40 ) + 40 )) (table)))) = 0))),
  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
|--
  EX (table_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) table_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table_2 ) ”
  &&  “ (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table_2)))) ) ”
  &&  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table_2)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table_2)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table_2)) )
  **  (IntArray.full_shape candidate 40 )
).

Definition P1018_return_wit_1 :=
(
forall (input: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full answer 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
|--
  EX (out: (@list Z)) ,
  “ (MaximumProduct input (k + 1 ) n (BigValue (out)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) out ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) out ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 out )
) \/
(
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
|--
  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) ) ”
  &&  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
).

Definition P1018_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
|--
  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) ) ”
.

Definition P1018_return_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) ) ”
.

Definition P1018_return_wit_1_split_goal_spatial :=
forall (input: (@list Z)) (n: Z) (k: Z) (dp: Z) (candidate: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
|--
  (IntArray.full_shape dp 13120 )
  **  (IntArray.full_shape candidate 40 )
.

Definition P1018_partial_solve_wit_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t < ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (t < ((8 * 41 ) * 40 )) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 13120) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (((dp + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp t 0 13120 table )
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (t: Z)  (PreH1 : (t >= ((8 * 41 ) * 40 ))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (0 <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) )) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.ge (9)) input )),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (t >= ((8 * 41 ) * 40 )) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= 13120) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (t) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (((dp + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp 0 0 13120 table )
  **  (IntArray.full digits n input )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_3 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (cut: Z)  (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : (ProductTableProgress input table n pieces endpoint )) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (cut < endpoint) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  (IntArray.full_shape candidate 40 )
  **  (IntArray.full digits n input )
  **  (IntArray.full dp 13120 table )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_4 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.ge (9)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) table )) (PreH20 : ((@Forall Z) (Z.ge (9)) table )) (PreH21 : ((@Forall Z) (Z.le (0)) acc )) (PreH22 : ((@Forall Z) (Z.ge (9)) acc )) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH25 : (ProductTableProgress input table n pieces endpoint )) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (s < endpoint) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ (cut <= s) ”
  &&  “ (s <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) )) ”
  &&  (((digits + (s * sizeof(INT)))) # Int  |-> (Znth s input 0))
  **  (IntArray.missing_i digits s 0 n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_5_pure :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.ge (9)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) table )) (PreH20 : ((@Forall Z) (Z.ge (9)) table )) (PreH21 : ((@Forall Z) (Z.le (0)) acc )) (PreH22 : ((@Forall Z) (Z.ge (9)) acc )) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH25 : (ProductTableProgress input table n pieces endpoint )) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((Znth s input 0) <= 9) ”
  &&  “ (0 <= (Znth s input 0)) ”
) \/
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1 ))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1 ) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Z) (Z.le (0)) input )) (PreH30 : ((@Forall Z) (Z.ge (9)) input )) (PreH31 : ((@Forall Z) (Z.le (0)) table )) (PreH32 : ((@Forall Z) (Z.ge (9)) table )) (PreH33 : ((@Forall Z) (Z.le (0)) acc )) (PreH34 : ((@Forall Z) (Z.ge (9)) acc )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH37 : (ProductTableProgress input table n pieces endpoint )) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= (Znth s input 0)) ”
  &&  “ ((Znth s input 0) <= 9) ”
).

Definition P1018_partial_solve_wit_5_pure_split_goal_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1 ))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1 ) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Z) (Z.le (0)) input )) (PreH30 : ((@Forall Z) (Z.ge (9)) input )) (PreH31 : ((@Forall Z) (Z.le (0)) table )) (PreH32 : ((@Forall Z) (Z.ge (9)) table )) (PreH33 : ((@Forall Z) (Z.le (0)) acc )) (PreH34 : ((@Forall Z) (Z.ge (9)) acc )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH37 : (ProductTableProgress input table n pieces endpoint )) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= (Znth s input 0)) ”
.

Definition P1018_partial_solve_wit_5_pure_split_goal_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1 ))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1 ) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Z) (Z.le (0)) input )) (PreH30 : ((@Forall Z) (Z.ge (9)) input )) (PreH31 : ((@Forall Z) (Z.le (0)) table )) (PreH32 : ((@Forall Z) (Z.ge (9)) table )) (PreH33 : ((@Forall Z) (Z.le (0)) acc )) (PreH34 : ((@Forall Z) (Z.ge (9)) acc )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH37 : (ProductTableProgress input table n pieces endpoint )) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((Znth s input 0) <= 9) ”
.

Definition P1018_partial_solve_wit_5_aux :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (best: Z) (pieces: Z) (endpoint: Z) (factor: Z) (cut: Z) (s: Z)  (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1 ))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1 ) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.ge (9)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) table )) (PreH20 : ((@Forall Z) (Z.ge (9)) table )) (PreH21 : ((@Forall Z) (Z.le (0)) acc )) (PreH22 : ((@Forall Z) (Z.ge (9)) acc )) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )) (PreH25 : (ProductTableProgress input table n pieces endpoint )) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) ))),
  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (0 <= (Znth s input 0)) ”
  &&  “ ((Znth s input 0) <= 9) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ (s < endpoint) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ (cut <= s) ”
  &&  “ (s <= endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (s)) )) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full factor 40 ((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((pieces - 1 ) * 41 ) + cut ) * 40 ) ((@sublist Z) (0) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_5 := P1018_partial_solve_wit_5_pure -> P1018_partial_solve_wit_5_aux.

Definition P1018_partial_solve_wit_6_pure :=
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z)  (PreH1 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut < endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : ((@Forall Z) (Z.le (0)) acc )) (PreH19 : ((@Forall Z) (Z.ge (9)) acc )) (PreH20 : (ProductTableProgress input table n pieces endpoint )) (PreH21 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH22 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))),
  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
) \/
(
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z)  (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1 ))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1 ) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Z) (Z.le (0)) input )) (PreH25 : ((@Forall Z) (Z.ge (9)) input )) (PreH26 : ((@Forall Z) (Z.le (0)) table )) (PreH27 : ((@Forall Z) (Z.ge (9)) table )) (PreH28 : ((@Forall Z) (Z.le (0)) acc )) (PreH29 : ((@Forall Z) (Z.ge (9)) acc )) (PreH30 : (ProductTableProgress input table n pieces endpoint )) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))),
  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
).

Definition P1018_partial_solve_wit_6_pure_split_goal_1 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z)  (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1 ))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1 ) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Z) (Z.le (0)) input )) (PreH25 : ((@Forall Z) (Z.ge (9)) input )) (PreH26 : ((@Forall Z) (Z.le (0)) table )) (PreH27 : ((@Forall Z) (Z.ge (9)) table )) (PreH28 : ((@Forall Z) (Z.le (0)) acc )) (PreH29 : ((@Forall Z) (Z.ge (9)) acc )) (PreH30 : (ProductTableProgress input table n pieces endpoint )) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))),
  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
.

Definition P1018_partial_solve_wit_6_pure_split_goal_2 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z)  (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1 ))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1 ) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Z) (Z.le (0)) input )) (PreH25 : ((@Forall Z) (Z.ge (9)) input )) (PreH26 : ((@Forall Z) (Z.le (0)) table )) (PreH27 : ((@Forall Z) (Z.ge (9)) table )) (PreH28 : ((@Forall Z) (Z.le (0)) acc )) (PreH29 : ((@Forall Z) (Z.ge (9)) acc )) (PreH30 : (ProductTableProgress input table n pieces endpoint )) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))),
  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pieces" ) )) # Int  |-> pieces)
  **  ((( &( "cut" ) )) # Int  |-> cut)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "endpoint" ) )) # Int  |-> endpoint)
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
.

Definition P1018_partial_solve_wit_6_aux :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z)  (PreH1 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH2 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1 ))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1 ) <= cut)) (PreH13 : (cut < endpoint)) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (9)) input )) (PreH16 : ((@Forall Z) (Z.le (0)) table )) (PreH17 : ((@Forall Z) (Z.ge (9)) table )) (PreH18 : ((@Forall Z) (Z.le (0)) acc )) (PreH19 : ((@Forall Z) (Z.ge (9)) acc )) (PreH20 : (ProductTableProgress input table n pieces endpoint )) (PreH21 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH22 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))),
  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.full (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) ) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_6 := P1018_partial_solve_wit_6_pure -> P1018_partial_solve_wit_6_aux.

Definition P1018_partial_solve_wit_7 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z)) (acc: (@list Z)) (factor: Z) (pieces: Z) (cut: Z) (best: Z) (endpoint: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1 ))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1 ) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Z) (Z.le (0)) input )) (PreH17 : ((@Forall Z) (Z.ge (9)) input )) (PreH18 : ((@Forall Z) (Z.le (0)) table )) (PreH19 : ((@Forall Z) (Z.ge (9)) table )) (PreH20 : ((@Forall Z) (Z.le (0)) acc )) (PreH21 : ((@Forall Z) (Z.ge (9)) acc )) (PreH22 : (ProductTableProgress input table n pieces endpoint )) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) )) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) ))) (PreH25 : (retval <> 0)),
  (IntArray.full candidate 40 acc )
  **  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (retval = 1) ”
  &&  “ ((BigValue (acc)) > (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table))))) ”
  &&  “ (factor = (dp + (((((pieces - 1 ) * 41 ) + cut ) * 40 ) * sizeof(INT)))) ”
  &&  “ (best = (dp + ((((pieces * 41 ) + endpoint ) * 40 ) * sizeof(INT)))) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ (1 <= pieces) ”
  &&  “ (pieces <= (k + 1 )) ”
  &&  “ (pieces <= endpoint) ”
  &&  “ (endpoint <= n) ”
  &&  “ ((pieces - 1 ) <= cut) ”
  &&  “ (cut < endpoint) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ ((@Forall Z) (Z.le (0)) acc ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) acc ) ”
  &&  “ (ProductTableProgress input table n pieces endpoint ) ”
  &&  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)))) ) ”
  &&  “ ((BigValue (acc)) = ((BigValue (((@sublist Z) (((((pieces - 1 ) * 41 ) + cut ) * 40 )) ((((((pieces - 1 ) * 41 ) + cut ) * 40 ) + 40 )) (table)))) * (DecimalSlice (input) (cut) (endpoint)) )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full best 40 ((@sublist Z) ((((pieces * 41 ) + endpoint ) * 40 )) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full candidate 40 acc )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 (((pieces * 41 ) + endpoint ) * 40 ) ((@sublist Z) (0) ((((pieces * 41 ) + endpoint ) * 40 )) (table)) )
  **  (IntArray.seg dp ((((pieces * 41 ) + endpoint ) * 40 ) + 40 ) 13120 ((@sublist Z) (((((pieces * 41 ) + endpoint ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full answer 40 initialAnswer )
.

Definition P1018_partial_solve_wit_8 :=
forall (input: (@list Z)) (initialAnswer: (@list Z)) (digits: Z) (n: Z) (k: Z) (dp: Z) (candidate: Z) (answer: Z) (table: (@list Z))  (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Z) (Z.le (0)) table )) (PreH7 : ((@Forall Z) (Z.ge (9)) table )) (PreH8 : (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) )),
  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )
|--
  “ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) table ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) table ) ”
  &&  “ (MaximumProduct input (k + 1 ) n (BigValue (((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)))) ) ”
  &&  (IntArray.full answer 40 initialAnswer )
  **  (IntArray.full (dp + (((((k + 1 ) * 41 ) + n ) * 40 ) * sizeof(INT))) 40 ((@sublist Z) (((((k + 1 ) * 41 ) + n ) * 40 )) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (table)) )
  **  (IntArray.full digits n input )
  **  (IntArray.seg dp 0 ((((k + 1 ) * 41 ) + n ) * 40 ) ((@sublist Z) (0) (((((k + 1 ) * 41 ) + n ) * 40 )) (table)) )
  **  (IntArray.seg dp (((((k + 1 ) * 41 ) + n ) * 40 ) + 40 ) 13120 ((@sublist Z) ((((((k + 1 ) * 41 ) + n ) * 40 ) + 40 )) (13120) (table)) )
  **  (IntArray.full_shape candidate 40 )
.

Module Type VC_Correct.


Axiom proof_of_clear_big_safety_wit_1 : clear_big_safety_wit_1.
Axiom proof_of_clear_big_safety_wit_2 : clear_big_safety_wit_2.
Axiom proof_of_clear_big_safety_wit_3 : clear_big_safety_wit_3.
Axiom proof_of_clear_big_safety_wit_4 : clear_big_safety_wit_4.
Axiom proof_of_clear_big_safety_wit_5 : clear_big_safety_wit_5.
Axiom proof_of_clear_big_entail_wit_1 : clear_big_entail_wit_1.
Axiom proof_of_clear_big_entail_wit_2 : clear_big_entail_wit_2.
Axiom proof_of_clear_big_return_wit_1 : clear_big_return_wit_1.
Axiom proof_of_clear_big_partial_solve_wit_1 : clear_big_partial_solve_wit_1.
Axiom proof_of_copy_big_safety_wit_1 : copy_big_safety_wit_1.
Axiom proof_of_copy_big_safety_wit_2 : copy_big_safety_wit_2.
Axiom proof_of_copy_big_safety_wit_3 : copy_big_safety_wit_3.
Axiom proof_of_copy_big_safety_wit_4 : copy_big_safety_wit_4.
Axiom proof_of_copy_big_entail_wit_1 : copy_big_entail_wit_1.
Axiom proof_of_copy_big_entail_wit_2 : copy_big_entail_wit_2.
Axiom proof_of_copy_big_return_wit_1 : copy_big_return_wit_1.
Axiom proof_of_copy_big_partial_solve_wit_1 : copy_big_partial_solve_wit_1.
Axiom proof_of_copy_big_partial_solve_wit_2 : copy_big_partial_solve_wit_2.
Axiom proof_of_append_product_safety_wit_1 : append_product_safety_wit_1.
Axiom proof_of_append_product_safety_wit_2 : append_product_safety_wit_2.
Axiom proof_of_append_product_safety_wit_3 : append_product_safety_wit_3.
Axiom proof_of_append_product_safety_wit_4 : append_product_safety_wit_4.
Axiom proof_of_append_product_safety_wit_5 : append_product_safety_wit_5.
Axiom proof_of_append_product_safety_wit_6 : append_product_safety_wit_6.
Axiom proof_of_append_product_safety_wit_7 : append_product_safety_wit_7.
Axiom proof_of_append_product_safety_wit_8 : append_product_safety_wit_8.
Axiom proof_of_append_product_safety_wit_9 : append_product_safety_wit_9.
Axiom proof_of_append_product_safety_wit_10 : append_product_safety_wit_10.
Axiom proof_of_append_product_safety_wit_11 : append_product_safety_wit_11.
Axiom proof_of_append_product_safety_wit_12 : append_product_safety_wit_12.
Axiom proof_of_append_product_safety_wit_13 : append_product_safety_wit_13.
Axiom proof_of_append_product_safety_wit_14 : append_product_safety_wit_14.
Axiom proof_of_append_product_entail_wit_1 : append_product_entail_wit_1.
Axiom proof_of_append_product_entail_wit_2 : append_product_entail_wit_2.
Axiom proof_of_append_product_return_wit_1 : append_product_return_wit_1.
Axiom proof_of_append_product_partial_solve_wit_1 : append_product_partial_solve_wit_1.
Axiom proof_of_append_product_partial_solve_wit_2 : append_product_partial_solve_wit_2.
Axiom proof_of_append_product_partial_solve_wit_3 : append_product_partial_solve_wit_3.
Axiom proof_of_greater_big_safety_wit_1 : greater_big_safety_wit_1.
Axiom proof_of_greater_big_safety_wit_2 : greater_big_safety_wit_2.
Axiom proof_of_greater_big_safety_wit_3 : greater_big_safety_wit_3.
Axiom proof_of_greater_big_safety_wit_4 : greater_big_safety_wit_4.
Axiom proof_of_greater_big_safety_wit_5 : greater_big_safety_wit_5.
Axiom proof_of_greater_big_safety_wit_6 : greater_big_safety_wit_6.
Axiom proof_of_greater_big_safety_wit_7 : greater_big_safety_wit_7.
Axiom proof_of_greater_big_entail_wit_1 : greater_big_entail_wit_1.
Axiom proof_of_greater_big_entail_wit_2 : greater_big_entail_wit_2.
Axiom proof_of_greater_big_return_wit_1 : greater_big_return_wit_1.
Axiom proof_of_greater_big_return_wit_2 : greater_big_return_wit_2.
Axiom proof_of_greater_big_return_wit_3 : greater_big_return_wit_3.
Axiom proof_of_greater_big_partial_solve_wit_1 : greater_big_partial_solve_wit_1.
Axiom proof_of_greater_big_partial_solve_wit_2 : greater_big_partial_solve_wit_2.
Axiom proof_of_greater_big_partial_solve_wit_3 : greater_big_partial_solve_wit_3.
Axiom proof_of_greater_big_partial_solve_wit_4 : greater_big_partial_solve_wit_4.
Axiom proof_of_P1018_safety_wit_1 : P1018_safety_wit_1.
Axiom proof_of_P1018_safety_wit_2 : P1018_safety_wit_2.
Axiom proof_of_P1018_safety_wit_3 : P1018_safety_wit_3.
Axiom proof_of_P1018_safety_wit_4 : P1018_safety_wit_4.
Axiom proof_of_P1018_safety_wit_5 : P1018_safety_wit_5.
Axiom proof_of_P1018_safety_wit_6 : P1018_safety_wit_6.
Axiom proof_of_P1018_safety_wit_7 : P1018_safety_wit_7.
Axiom proof_of_P1018_safety_wit_8 : P1018_safety_wit_8.
Axiom proof_of_P1018_safety_wit_9 : P1018_safety_wit_9.
Axiom proof_of_P1018_safety_wit_10 : P1018_safety_wit_10.
Axiom proof_of_P1018_safety_wit_11 : P1018_safety_wit_11.
Axiom proof_of_P1018_safety_wit_12 : P1018_safety_wit_12.
Axiom proof_of_P1018_safety_wit_13 : P1018_safety_wit_13.
Axiom proof_of_P1018_safety_wit_14 : P1018_safety_wit_14.
Axiom proof_of_P1018_safety_wit_15 : P1018_safety_wit_15.
Axiom proof_of_P1018_safety_wit_16 : P1018_safety_wit_16.
Axiom proof_of_P1018_safety_wit_17 : P1018_safety_wit_17.
Axiom proof_of_P1018_safety_wit_18 : P1018_safety_wit_18.
Axiom proof_of_P1018_safety_wit_19 : P1018_safety_wit_19.
Axiom proof_of_P1018_safety_wit_20 : P1018_safety_wit_20.
Axiom proof_of_P1018_safety_wit_21 : P1018_safety_wit_21.
Axiom proof_of_P1018_safety_wit_22 : P1018_safety_wit_22.
Axiom proof_of_P1018_safety_wit_23 : P1018_safety_wit_23.
Axiom proof_of_P1018_safety_wit_24 : P1018_safety_wit_24.
Axiom proof_of_P1018_safety_wit_25 : P1018_safety_wit_25.
Axiom proof_of_P1018_safety_wit_26 : P1018_safety_wit_26.
Axiom proof_of_P1018_safety_wit_27 : P1018_safety_wit_27.
Axiom proof_of_P1018_safety_wit_28 : P1018_safety_wit_28.
Axiom proof_of_P1018_safety_wit_29 : P1018_safety_wit_29.
Axiom proof_of_P1018_safety_wit_30 : P1018_safety_wit_30.
Axiom proof_of_P1018_safety_wit_31 : P1018_safety_wit_31.
Axiom proof_of_P1018_safety_wit_32 : P1018_safety_wit_32.
Axiom proof_of_P1018_safety_wit_33 : P1018_safety_wit_33.
Axiom proof_of_P1018_safety_wit_34 : P1018_safety_wit_34.
Axiom proof_of_P1018_safety_wit_35 : P1018_safety_wit_35.
Axiom proof_of_P1018_safety_wit_36 : P1018_safety_wit_36.
Axiom proof_of_P1018_safety_wit_37 : P1018_safety_wit_37.
Axiom proof_of_P1018_safety_wit_38 : P1018_safety_wit_38.
Axiom proof_of_P1018_safety_wit_39 : P1018_safety_wit_39.
Axiom proof_of_P1018_safety_wit_40 : P1018_safety_wit_40.
Axiom proof_of_P1018_safety_wit_41 : P1018_safety_wit_41.
Axiom proof_of_P1018_safety_wit_42 : P1018_safety_wit_42.
Axiom proof_of_P1018_safety_wit_43 : P1018_safety_wit_43.
Axiom proof_of_P1018_safety_wit_44 : P1018_safety_wit_44.
Axiom proof_of_P1018_safety_wit_45 : P1018_safety_wit_45.
Axiom proof_of_P1018_safety_wit_46 : P1018_safety_wit_46.
Axiom proof_of_P1018_safety_wit_47 : P1018_safety_wit_47.
Axiom proof_of_P1018_entail_wit_1 : P1018_entail_wit_1.
Axiom proof_of_P1018_entail_wit_2 : P1018_entail_wit_2.
Axiom proof_of_P1018_entail_wit_3 : P1018_entail_wit_3.
Axiom proof_of_P1018_entail_wit_4 : P1018_entail_wit_4.
Axiom proof_of_P1018_entail_wit_5 : P1018_entail_wit_5.
Axiom proof_of_P1018_entail_wit_6 : P1018_entail_wit_6.
Axiom proof_of_P1018_entail_wit_7 : P1018_entail_wit_7.
Axiom proof_of_P1018_entail_wit_8 : P1018_entail_wit_8.
Axiom proof_of_P1018_entail_wit_9_1 : P1018_entail_wit_9_1.
Axiom proof_of_P1018_entail_wit_9_2 : P1018_entail_wit_9_2.
Axiom proof_of_P1018_entail_wit_10_1 : P1018_entail_wit_10_1.
Axiom proof_of_P1018_entail_wit_10_2 : P1018_entail_wit_10_2.
Axiom proof_of_P1018_entail_wit_11_1 : P1018_entail_wit_11_1.
Axiom proof_of_P1018_entail_wit_11_2 : P1018_entail_wit_11_2.
Axiom proof_of_P1018_entail_wit_12 : P1018_entail_wit_12.
Axiom proof_of_P1018_entail_wit_13 : P1018_entail_wit_13.
Axiom proof_of_P1018_entail_wit_14 : P1018_entail_wit_14.
Axiom proof_of_P1018_return_wit_1 : P1018_return_wit_1.
Axiom proof_of_P1018_partial_solve_wit_1 : P1018_partial_solve_wit_1.
Axiom proof_of_P1018_partial_solve_wit_2 : P1018_partial_solve_wit_2.
Axiom proof_of_P1018_partial_solve_wit_3 : P1018_partial_solve_wit_3.
Axiom proof_of_P1018_partial_solve_wit_4 : P1018_partial_solve_wit_4.
Axiom proof_of_P1018_partial_solve_wit_5_pure : P1018_partial_solve_wit_5_pure.
Axiom proof_of_P1018_partial_solve_wit_5 : P1018_partial_solve_wit_5.
Axiom proof_of_P1018_partial_solve_wit_6_pure : P1018_partial_solve_wit_6_pure.
Axiom proof_of_P1018_partial_solve_wit_6 : P1018_partial_solve_wit_6.
Axiom proof_of_P1018_partial_solve_wit_7 : P1018_partial_solve_wit_7.
Axiom proof_of_P1018_partial_solve_wit_8 : P1018_partial_solve_wit_8.

End VC_Correct.
