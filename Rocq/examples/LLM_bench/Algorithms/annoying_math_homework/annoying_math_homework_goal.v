From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_lib.
Local Open Scope sac.

Module Specs.
Module interval_digits_sum.
Definition default : naive_C_Rules.Spec ([i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (IntervalDigitSum x y retval ) ”
  &&  emp))
  F.
End interval_digits_sum.
Module prefix_digits_sum.
Definition default : naive_C_Rules.Spec ([i64;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (dp_l: (@list Z)),
HoareFun ([i64;  * i32;  * i32], i32)%ctype
  (fun '((_ as x), ((_ as dp), (_ as digits))) =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )))
  (fun '((_ as x), ((_ as dp), (_ as digits))) retval =>
  (“ (PrefixDigitSum x retval ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )))
  F.
End prefix_digits_sum.
Module digits_sum_init.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as dp), (_ as power)) =>
  ((IntArray.undef_full dp 200 )
  **  (IntArray.undef_full power 20 )))
  (fun '((_ as dp), (_ as power)) (_ : unit) =>
  (EX (dp_l: (@list Z))  (power_l: (@list Z)) ,
  “ (DigitDPTable dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )))
  F.
End digits_sum_init.
End Specs.

Module FnPtrSpec.
Module interval_digits_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "interval_digits_sum" ) ) Specs.interval_digits_sum.default.
End interval_digits_sum.
Module prefix_digits_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "prefix_digits_sum" ) ) Specs.prefix_digits_sum.default.
End prefix_digits_sum.
Module digits_sum_init.
Definition default : Assertion :=
  func_ptr_spec ( &( "digits_sum_init" ) ) Specs.digits_sum_init.default.
End digits_sum_init.
End FnPtrSpec.

(*----- Function digits_sum_init -----*)

Definition digits_sum_init_safety_wit_1 :=
forall (dp: Z) (power: Z) ,
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_full power 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_2 :=
forall (dp: Z) (power: Z) ,
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_full power 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_3 :=
forall (dp: Z) (power: Z) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (((power + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg power 1 20 )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.undef_full dp 200 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_4 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Z) (power_l)) = i)) (PreH4 : (PowerPrefix power_l i )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (20 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 20) ”
.

Definition digits_sum_init_safety_wit_5 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  ((( &( "bef" ) )) # Int64  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition digits_sum_init_safety_wit_6 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  ((( &( "bef" ) )) # Int64  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_7 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition digits_sum_init_safety_wit_8 :=
(
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) power_l 0) * 10 )) ”
) \/
(
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) power_l 0) * 10 )) ”
).

Definition digits_sum_init_safety_wit_8_split_goal_1 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) <= INT64_MAX) ”
.

Definition digits_sum_init_safety_wit_8_split_goal_2 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) power_l 0) * 10 )) ”
.

Definition digits_sum_init_safety_wit_9 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_10 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  ((( &( "bef" ) )) # Int64  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition digits_sum_init_safety_wit_11 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 (i + 1 ) ((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))) )
  **  (IntArray.undef_seg power (i + 1 ) 20 )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition digits_sum_init_safety_wit_12 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 (i + 1 ) ((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))) )
  **  (IntArray.undef_seg power (i + 1 ) 20 )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full dp 200 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_13 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_14 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH4 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH5 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg dp 0 (i * 10 ) dp_l )
  **  (IntArray.undef_seg dp (i * 10 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (20 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 20) ”
.

Definition digits_sum_init_safety_wit_15 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg dp 0 (i * 10 ) dp_l )
  **  (IntArray.undef_seg dp (i * 10 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_16 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < 20)) (PreH3 : (0 <= j)) (PreH4 : (j <= 10)) (PreH5 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH6 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH7 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_17 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (((i * 10 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 10 ) + j )) ”
.

Definition digits_sum_init_safety_wit_18 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ ((i * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 10 )) ”
.

Definition digits_sum_init_safety_wit_19 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_20 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_21 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 (((i * 10 ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (((i * 10 ) + j ) + 1 ) 200 )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full power 20 power_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition digits_sum_init_safety_wit_22 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 (((i * 10 ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (((i * 10 ) + j ) + 1 ) 200 )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full power 20 power_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_23 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition digits_sum_init_safety_wit_24 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_25 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.seg dp 0 (i * 10 ) dp_l )
  **  (IntArray.undef_seg dp (i * 10 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_26 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j <= 10)) (PreH3 : (((@Zlength Z) (dp_l)) = 200)) (PreH4 : (DigitDPBaseProgress dp_l j )) (PreH5 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_27 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ ((10 + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (10 + j )) ”
.

Definition digits_sum_init_safety_wit_28 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_29 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) ((10 + j )) (j) (dp_l)) )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full power 20 power_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition digits_sum_init_safety_wit_30 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) ((10 + j )) (j) (dp_l)) )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full power 20 power_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_31 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition digits_sum_init_safety_wit_32 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (2 <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Z) (dp_l)) = 200)) (PreH4 : (DigitDPOuterProgress dp_l i )) (PreH5 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (20 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 20) ”
.

Definition digits_sum_init_safety_wit_33 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_34 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (2 <= i)) (PreH2 : (i < 20)) (PreH3 : (0 <= j)) (PreH4 : (j <= 10)) (PreH5 : (((@Zlength Z) (dp_l)) = 200)) (PreH6 : (DigitDPRowProgress dp_l i j )) (PreH7 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_35 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digits_sum_init_safety_wit_36 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (2 <= i)) (PreH2 : (i < 20)) (PreH3 : (0 <= j)) (PreH4 : (j < 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= 10)) (PreH7 : (((@Zlength Z) (dp_l)) = 200)) (PreH8 : (DigitDPCellProgress dp_l i j k )) (PreH9 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_37 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "sub_power" ) )) # Int64  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ ((i - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition digits_sum_init_safety_wit_38 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "sub_power" ) )) # Int64  |->_)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition digits_sum_init_safety_wit_39 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition digits_sum_init_safety_wit_40 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) )) ”
) \/
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) )) ”
).

Definition digits_sum_init_safety_wit_40_split_goal_1 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition digits_sum_init_safety_wit_40_split_goal_2 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) )) ”
.

Definition digits_sum_init_safety_wit_41 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((((Znth (i - 2 ) power_l 0) * j ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition digits_sum_init_safety_wit_42 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (i - 2 ) power_l 0) * j ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 2 ) power_l 0) * j )) ”
) \/
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (i - 2 ) power_l 0) * j ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 2 ) power_l 0) * j )) ”
).

Definition digits_sum_init_safety_wit_42_split_goal_1 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth (i - 2 ) power_l 0) * j ) <= INT64_MAX) ”
.

Definition digits_sum_init_safety_wit_42_split_goal_2 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((INT64_MIN) <= ((Znth (i - 2 ) power_l 0) * j )) ”
.

Definition digits_sum_init_safety_wit_43 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((((i - 1 ) * 10 ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * 10 ) + k )) ”
.

Definition digits_sum_init_safety_wit_44 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((i - 1 ) * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * 10 )) ”
.

Definition digits_sum_init_safety_wit_45 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition digits_sum_init_safety_wit_46 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_47 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_48 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition digits_sum_init_safety_wit_49 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |->_)
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition digits_sum_init_safety_wit_50 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition digits_sum_init_safety_wit_51 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) )) ”
) \/
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) )) ”
).

Definition digits_sum_init_safety_wit_51_split_goal_1 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition digits_sum_init_safety_wit_51_split_goal_2 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((INT64_MIN) <= ((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) )) ”
.

Definition digits_sum_init_safety_wit_52 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "new_dp" ) )) # Int64  |->_)
  **  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((i * 10 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 10 ) + j )) ”
.

Definition digits_sum_init_safety_wit_53 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "new_dp" ) )) # Int64  |->_)
  **  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((i * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 10 )) ”
.

Definition digits_sum_init_safety_wit_54 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "new_dp" ) )) # Int64  |->_)
  **  (IntArray.full dp 200 dp_l )
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_55 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition digits_sum_init_safety_wit_56 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |-> (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((i * 10 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 10 ) + j )) ”
.

Definition digits_sum_init_safety_wit_57 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |-> (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((i * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 10 )) ”
.

Definition digits_sum_init_safety_wit_58 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  ((( &( "new_dp" ) )) # Int64  |-> (((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "moving" ) )) # Int64  |-> (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full power 20 power_l )
  **  ((( &( "sub_power" ) )) # Int64  |-> (Znth (i - 2 ) power_l 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition digits_sum_init_safety_wit_59 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)) )
  **  (IntArray.full power 20 power_l )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition digits_sum_init_safety_wit_60 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)) )
  **  (IntArray.full power 20 power_l )
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_61 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition digits_sum_init_safety_wit_62 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_safety_wit_63 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition digits_sum_init_safety_wit_64 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digits_sum_init_entail_wit_1 :=
(
forall (dp: Z) (power: Z) ,
  (((power + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg power 1 20 )
  **  (IntArray.undef_full dp 200 )
|--
  EX (power_l: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= 20) ”
  &&  “ (((@Zlength Z) (power_l)) = 1) ”
  &&  “ (PowerPrefix power_l 1 ) ”
  &&  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 1 power_l )
  **  (IntArray.undef_seg power 1 20 )
) \/
(
forall (power: Z)  (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)),
  (((power + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (power_l: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= 20) ”
  &&  “ (((@Zlength Z) (power_l)) = 1) ”
  &&  “ (PowerPrefix power_l 1 ) ”
  &&  (IntArray.seg power 0 1 power_l )
).

Definition digits_sum_init_entail_wit_2 :=
(
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 (i + 1 ) ((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))) )
  **  (IntArray.undef_seg power (i + 1 ) 20 )
  **  (IntArray.undef_full dp 200 )
|--
  EX (power_l_2: (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 20) ”
  &&  “ (((@Zlength Z) (power_l_2)) = (i + 1 )) ”
  &&  “ (PowerPrefix power_l_2 (i + 1 ) ) ”
  &&  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 (i + 1 ) power_l_2 )
  **  (IntArray.undef_seg power (i + 1 ) 20 )
) \/
(
forall (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  TT && emp 
|--
  “ (PowerPrefix ((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))) (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_2_split_goal_1 :=
forall (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (PowerPrefix ((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))) (i + 1 ) )
.

Definition digits_sum_init_entail_wit_2_split_goal_2 :=
forall (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (((@Zlength Z) (((@app Z) (power_l) (((@cons Z) ((signed_last_nbits ((((Znth ((i - 1 ) - 0 ) power_l 0) * 10 ) % ( 1000000007 ) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition digits_sum_init_entail_wit_3 :=
(
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  EX (dp_l: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 20) ”
  &&  “ (((@Zlength Z) (dp_l)) = (0 * 10 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.seg dp 0 (0 * 10 ) dp_l )
  **  (IntArray.undef_seg dp (0 * 10 ) 200 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.undef_full dp 200 )
|--
  EX (dp_l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 20) ”
  &&  “ (((@Zlength Z) (dp_l)) = (0 * 10 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.seg dp 0 (0 * 10 ) dp_l )
  **  (IntArray.undef_seg dp (0 * 10 ) 200 )
).

Definition digits_sum_init_entail_wit_4 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  (IntArray.seg dp 0 (i * 10 ) dp_l )
  **  (IntArray.undef_seg dp (i * 10 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i * 10 ) + 0 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.seg dp 0 ((i * 10 ) + 0 ) dp_l_2 )
  **  (IntArray.undef_seg dp ((i * 10 ) + 0 ) 200 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  (IntArray.seg dp 0 (i * 10 ) dp_l )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i * 10 ) + 0 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.seg dp 0 ((i * 10 ) + 0 ) dp_l_2 )
).

Definition digits_sum_init_entail_wit_5 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 (((i * 10 ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (((i * 10 ) + j ) + 1 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i * 10 ) + (j + 1 ) )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.seg dp 0 ((i * 10 ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg dp ((i * 10 ) + (j + 1 ) ) 200 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 (((i * 10 ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i * 10 ) + (j + 1 ) )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.seg dp 0 ((i * 10 ) + (j + 1 ) ) dp_l_2 )
).

Definition digits_sum_init_entail_wit_6 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 20) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i + 1 ) * 10 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.seg dp 0 ((i + 1 ) * 10 ) dp_l_2 )
  **  (IntArray.undef_seg dp ((i + 1 ) * 10 ) 200 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 20) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = ((i + 1 ) * 10 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l_2 ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.seg dp 0 ((i + 1 ) * 10 ) dp_l_2 )
).

Definition digits_sum_init_entail_wit_7 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  (IntArray.seg dp 0 (i * 10 ) dp_l )
  **  (IntArray.undef_seg dp (i * 10 ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPBaseProgress dp_l_2 0 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPBaseProgress dp_l 0 ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_7_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (0 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = (i * 10 ))) (PreH5 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH6 : (PowerTable power_l )),
  (DigitDPBaseProgress dp_l 0 )
.

Definition digits_sum_init_entail_wit_8 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) ((10 + j )) (j) (dp_l)) )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPBaseProgress dp_l_2 (j + 1 ) ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPBaseProgress ((@replace_Znth Z) ((10 + j )) (j) (dp_l)) (j + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((10 + j )) (j) (dp_l)))) = 200) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_8_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (DigitDPBaseProgress ((@replace_Znth Z) ((10 + j )) (j) (dp_l)) (j + 1 ) )
.

Definition digits_sum_init_entail_wit_8_split_goal_2 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (((@Zlength Z) (((@replace_Znth Z) ((10 + j )) (j) (dp_l)))) = 200)
.

Definition digits_sum_init_entail_wit_9 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= 2) ”
  &&  “ (2 <= 20) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPOuterProgress dp_l_2 2 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPOuterProgress dp_l 2 ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_9_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (DigitDPOuterProgress dp_l 2 )
.

Definition digits_sum_init_entail_wit_10 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPRowProgress dp_l_2 i 0 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPRowProgress dp_l i 0 ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_10_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  (DigitDPRowProgress dp_l i 0 )
.

Definition digits_sum_init_entail_wit_11 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l_2 i j 0 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPCellProgress dp_l i j 0 ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_11_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  (DigitDPCellProgress dp_l i j 0 )
.

Definition digits_sum_init_entail_wit_12 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 ((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)) )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l_2 i j (k + 1 ) ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPCellProgress ((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)) i j (k + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)))) = 200) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_12_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (DigitDPCellProgress ((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)) i j (k + 1 ) )
.

Definition digits_sum_init_entail_wit_12_split_goal_2 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (((@Zlength Z) (((@replace_Znth Z) (((i * 10 ) + j )) ((signed_last_nbits ((((Znth ((i * 10 ) + j ) dp_l 0) + (((Znth (((i - 1 ) * 10 ) + k ) dp_l 0) + (((Znth (i - 2 ) power_l 0) * j ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) (dp_l)))) = 200)
.

Definition digits_sum_init_entail_wit_13 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 10) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPRowProgress dp_l_2 i (j + 1 ) ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPRowProgress dp_l i (j + 1 ) ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_13_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (DigitDPRowProgress dp_l i (j + 1 ) )
.

Definition digits_sum_init_entail_wit_14 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 20) ”
  &&  “ (((@Zlength Z) (dp_l_2)) = 200) ”
  &&  “ (DigitDPOuterProgress dp_l_2 (i + 1 ) ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPOuterProgress dp_l (i + 1 ) ) ”
  &&  emp
).

Definition digits_sum_init_entail_wit_14_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j )) (PreH8 : (PowerTable power_l )),
  (DigitDPOuterProgress dp_l (i + 1 ) )
.

Definition digits_sum_init_return_wit_1 :=
(
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  EX (dp_l_2: (@list Z))  (power_l_2: (@list Z)) ,
  “ (DigitDPTable dp_l_2 ) ”
  &&  “ (PowerTable power_l_2 ) ”
  &&  (IntArray.full dp 200 dp_l_2 )
  **  (IntArray.full power 20 power_l_2 )
) \/
(
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  TT && emp 
|--
  “ (DigitDPTable dp_l ) ”
  &&  emp
).

Definition digits_sum_init_return_wit_1_split_goal_1 :=
forall (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i )) (PreH6 : (PowerTable power_l )),
  (DigitDPTable dp_l )
.

Definition digits_sum_init_partial_solve_wit_1 :=
forall (dp: Z) (power: Z) ,
  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_full power 20 )
|--
  (((power + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg power 1 20 )
  **  (IntArray.undef_full dp 200 )
.

Definition digits_sum_init_partial_solve_wit_2 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.undef_full dp 200 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (i < 20) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 20) ”
  &&  “ (((@Zlength Z) (power_l)) = i) ”
  &&  “ (PowerPrefix power_l i ) ”
  &&  (((power + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((i - 1 ) - 0 ) power_l 0))
  **  (IntArray.missing_i power (i - 1 ) 0 i power_l )
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
.

Definition digits_sum_init_partial_solve_wit_3 :=
forall (dp: Z) (power: Z) (power_l: (@list Z)) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Z) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i )),
  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_full dp 200 )
  **  (IntArray.undef_seg power i 20 )
|--
  “ (i < 20) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 20) ”
  &&  “ (((@Zlength Z) (power_l)) = i) ”
  &&  “ (PowerPrefix power_l i ) ”
  &&  (((power + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg power (i + 1 ) 20 )
  **  (IntArray.seg power 0 i power_l )
  **  (IntArray.undef_full dp 200 )
.

Definition digits_sum_init_partial_solve_wit_4 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Z) (dp_l)) = ((i * 10 ) + j ))) (PreH7 : ((@Forall Z) ((@eq Z) (0)) dp_l )) (PreH8 : (PowerTable power_l )),
  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.undef_seg dp ((i * 10 ) + j ) 200 )
  **  (IntArray.full power 20 power_l )
|--
  “ (j < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = ((i * 10 ) + j )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((dp + (((i * 10 ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg dp (((i * 10 ) + j ) + 1 ) 200 )
  **  (IntArray.seg dp 0 ((i * 10 ) + j ) dp_l )
  **  (IntArray.full power 20 power_l )
.

Definition digits_sum_init_partial_solve_wit_5 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (j: Z)  (PreH1 : (j < 10)) (PreH2 : (0 <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Z) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j )) (PreH6 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (j < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = 200) ”
  &&  “ (DigitDPBaseProgress dp_l j ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((dp + ((10 + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp (10 + j ) 0 200 dp_l )
  **  (IntArray.full power 20 power_l )
.

Definition digits_sum_init_partial_solve_wit_6 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (k < 10) ”
  &&  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l i j k ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((power + ((i - 2 ) * sizeof(INT)))) # Int  |-> (Znth (i - 2 ) power_l 0))
  **  (IntArray.missing_i power (i - 2 ) 0 20 power_l )
  **  (IntArray.full dp 200 dp_l )
.

Definition digits_sum_init_partial_solve_wit_7 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full power 20 power_l )
  **  (IntArray.full dp 200 dp_l )
|--
  “ (k < 10) ”
  &&  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l i j k ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((dp + ((((i - 1 ) * 10 ) + k ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * 10 ) + k ) dp_l 0))
  **  (IntArray.missing_i dp (((i - 1 ) * 10 ) + k ) 0 200 dp_l )
  **  (IntArray.full power 20 power_l )
.

Definition digits_sum_init_partial_solve_wit_8 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (k < 10) ”
  &&  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l i j k ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((dp + (((i * 10 ) + j ) * sizeof(INT)))) # Int  |-> (Znth ((i * 10 ) + j ) dp_l 0))
  **  (IntArray.missing_i dp ((i * 10 ) + j ) 0 200 dp_l )
  **  (IntArray.full power 20 power_l )
.

Definition digits_sum_init_partial_solve_wit_9 :=
forall (dp: Z) (power: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : (0 <= j)) (PreH5 : (j < 10)) (PreH6 : (0 <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Z) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k )) (PreH10 : (PowerTable power_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )
|--
  “ (k < 10) ”
  &&  “ (2 <= i) ”
  &&  “ (i < 20) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (((@Zlength Z) (dp_l)) = 200) ”
  &&  “ (DigitDPCellProgress dp_l i j k ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (((dp + (((i * 10 ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp ((i * 10 ) + j ) 0 200 dp_l )
  **  (IntArray.full power 20 power_l )
.

(*----- Function prefix_digits_sum -----*)

Definition prefix_digits_sum_safety_wit_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l )),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_3 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l )),
  ((( &( "power_ll" ) )) # Int64  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_4 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l )),
  ((( &( "power_ll" ) )) # Int64  |-> 1)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_5 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (x < 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  ((( &( "power_ll" ) )) # Int64  |-> 1)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_6 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (x >= 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "power_ll" ) )) # Int64  |-> 1)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_7 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (m = 0)) (PreH4 : (ans = 0)) (PreH5 : (power_ll = 1)) (PreH6 : (0 <= i)) (PreH7 : (i <= 20)) (PreH8 : (((@Zlength Z) (digits_l)) = i)) (PreH9 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH10 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 i digits_l )
  **  (IntArray.undef_seg digits i 20 )
|--
  “ (20 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 20) ”
.

Definition prefix_digits_sum_safety_wit_8 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 i digits_l )
  **  (IntArray.undef_seg digits i 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_9 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) 20 )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prefix_digits_sum_safety_wit_10 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) 20 )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_11 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition prefix_digits_sum_safety_wit_12 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_13 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((tmpx <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_14 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_15 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (IntArray.full digits 20 ((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)) )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((tmpx <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_16 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (IntArray.full digits 20 ((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)) )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_17 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_18 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((power_ll * 10 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (power_ll * 10 )) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((power_ll * 10 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (power_ll * 10 )) ”
).

Definition prefix_digits_sum_safety_wit_18_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((power_ll * 10 ) <= INT64_MAX) ”
.

Definition prefix_digits_sum_safety_wit_18_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((INT64_MIN) <= (power_ll * 10 )) ”
.

Definition prefix_digits_sum_safety_wit_19 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_20 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> (power_ll * 10 ))
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prefix_digits_sum_safety_wit_21 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "power_ll" ) )) # Int64  |-> (power_ll * 10 ))
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_22 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (tmpx = 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= m)) (PreH6 : (m <= 19)) (PreH7 : (0 <= ans)) (PreH8 : (ans < 1000000007)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (AccumulatedDigitSumCorrect x i ans )) (PreH13 : (OuterDigitPositionPower i power_ll )) (PreH14 : (DigitDPTable dp_l )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_23 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prefix_digits_sum_safety_wit_24 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ (((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) <> (INT_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_25 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth ((i * 10 ) + j ) dp_l 0) )) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth ((i * 10 ) + j ) dp_l 0) )) ”
).

Definition prefix_digits_sum_safety_wit_25_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) <= INT_MAX) ”
.

Definition prefix_digits_sum_safety_wit_25_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ ((INT_MIN) <= (ans + (Znth ((i * 10 ) + j ) dp_l 0) )) ”
.

Definition prefix_digits_sum_safety_wit_26 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((i * 10 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 10 ) + j )) ”
.

Definition prefix_digits_sum_safety_wit_27 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((i * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 10 )) ”
.

Definition prefix_digits_sum_safety_wit_28 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_29 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition prefix_digits_sum_safety_wit_30 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ))
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prefix_digits_sum_safety_wit_31 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ))
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_32 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((x ÷ power_ll ) <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_33 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
  &&  “ (power_ll <> 0) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
  &&  “ (power_ll <> 0) ”
).

Definition prefix_digits_sum_safety_wit_33_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
.

Definition prefix_digits_sum_safety_wit_33_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (power_ll <> 0) ”
.

Definition prefix_digits_sum_safety_wit_34 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "current_digit" ) )) # Int64  |->_)
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_35 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((((x % ( power_ll ) ) + 1 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_36 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((x % ( power_ll ) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((x % ( power_ll ) ) + 1 )) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((x % ( power_ll ) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((x % ( power_ll ) ) + 1 )) ”
).

Definition prefix_digits_sum_safety_wit_36_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((x % ( power_ll ) ) + 1 ) <= INT64_MAX) ”
.

Definition prefix_digits_sum_safety_wit_36_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((INT64_MIN) <= ((x % ( power_ll ) ) + 1 )) ”
.

Definition prefix_digits_sum_safety_wit_37 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
  &&  “ (power_ll <> 0) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
  &&  “ (power_ll <> 0) ”
).

Definition prefix_digits_sum_safety_wit_37_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((x <> (INT64_MIN)) \/ (power_ll <> (-1))) ”
.

Definition prefix_digits_sum_safety_wit_37_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (power_ll <> 0) ”
.

Definition prefix_digits_sum_safety_wit_38 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_safety_wit_39 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "lower_digits" ) )) # Int64  |->_)
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition prefix_digits_sum_safety_wit_40 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_41 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) )) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) )) ”
).

Definition prefix_digits_sum_safety_wit_41_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) <= INT64_MAX) ”
.

Definition prefix_digits_sum_safety_wit_41_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((INT64_MIN) <= ((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) )) ”
.

Definition prefix_digits_sum_safety_wit_42 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "moving" ) )) # Int64  |->_)
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition prefix_digits_sum_safety_wit_43 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_44 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) )) ”
) \/
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) )) ”
).

Definition prefix_digits_sum_safety_wit_44_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition prefix_digits_sum_safety_wit_44_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((INT64_MIN) <= (ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) )) ”
.

Definition prefix_digits_sum_safety_wit_45 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((( &( "new_ans" ) )) # Int64  |->_)
  **  ((( &( "moving" ) )) # Int64  |-> (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ))
  **  ((( &( "lower_digits" ) )) # Int64  |-> (((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ))
  **  ((( &( "current_digit" ) )) # Int64  |-> ((x ÷ power_ll ) % ( 10 ) ))
  **  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition prefix_digits_sum_safety_wit_46 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)))
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((power_ll <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition prefix_digits_sum_safety_wit_47 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)))
  **  ((( &( "power_ll" ) )) # Int64  |-> power_ll)
  **  (IntArray.full dp 200 dp_l )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition prefix_digits_sum_safety_wit_48 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)))
  **  ((( &( "power_ll" ) )) # Int64  |-> (power_ll ÷ 10 ))
  **  (IntArray.full dp 200 dp_l )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition prefix_digits_sum_safety_wit_49 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "tmpx" ) )) # Int64  |-> tmpx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "ans" ) )) # Int  |-> (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)))
  **  ((( &( "power_ll" ) )) # Int64  |-> (power_ll ÷ 10 ))
  **  (IntArray.full dp 200 dp_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prefix_digits_sum_entail_wit_1 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (x >= 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  EX (digits_l: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (1 = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 20) ”
  &&  “ (((@Zlength Z) (digits_l)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) digits_l ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 0 digits_l )
  **  (IntArray.undef_seg digits 0 20 )
) \/
(
forall (dp_l: (@list Z)) (x: Z)  (PreH1 : (x >= 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (0)) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_1_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z)  (PreH1 : (x >= 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  ((@Forall Z) ((@eq Z) (0)) (@nil Z) )
.

Definition prefix_digits_sum_entail_wit_1_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z)  (PreH1 : (x >= 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition prefix_digits_sum_entail_wit_2 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) 20 )
  **  (IntArray.full dp 200 dp_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (m = 0) ”
  &&  “ (ans = 0) ”
  &&  “ (power_ll = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 20) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = (i + 1 )) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) digits_l_2 ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 (i + 1 ) digits_l_2 )
  **  (IntArray.undef_seg digits (i + 1 ) 20 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (0)) ((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_2_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  ((@Forall Z) ((@eq Z) (0)) ((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))) )
.

Definition prefix_digits_sum_entail_wit_2_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (((@Zlength Z) (((@app Z) (digits_l) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition prefix_digits_sum_entail_wit_3 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 i digits_l )
  **  (IntArray.undef_seg digits i 20 )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (ans = 0) ”
  &&  “ (power_ll = 1) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (x >= 0) ”
  &&  “ ((x <> 0) -> (m < 19)) ”
  &&  “ ((x = 0) -> (1 <= m)) ”
  &&  “ ((x = 0) -> (ExtractedDigitCount x m )) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m x ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (ExtractedDigitBuffer x digits_l 0 x ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_3_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (ExtractedDigitBuffer x digits_l 0 x )
.

Definition prefix_digits_sum_entail_wit_4 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (IntArray.full digits 20 ((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)) )
  **  (IntArray.full dp 200 dp_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (ans = 0) ”
  &&  “ (power_ll = 1) ”
  &&  “ (0 <= (m + 1 )) ”
  &&  “ ((m + 1 ) <= 19) ”
  &&  “ ((tmpx ÷ 10 ) >= 0) ”
  &&  “ (((tmpx ÷ 10 ) <> 0) -> ((m + 1 ) < 19)) ”
  &&  “ (((tmpx ÷ 10 ) = 0) -> (1 <= (m + 1 ))) ”
  &&  “ (((tmpx ÷ 10 ) = 0) -> (ExtractedDigitCount x (m + 1 ) )) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 (m + 1 ) (tmpx ÷ 10 ) ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  TT && emp 
|--
  “ (ExtractedDigitBuffer x ((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)) (m + 1 ) (tmpx ÷ 10 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)))) = 20) ”
  &&  “ (((tmpx ÷ 10 ) = 0) -> (ExtractedDigitCount x (m + 1 ) )) ”
  &&  “ (((tmpx ÷ 10 ) <> 0) -> ((m + 1 ) < 19)) ”
  &&  “ ((tmpx ÷ 10 ) >= 0) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_4_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (ExtractedDigitBuffer x ((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)) (m + 1 ) (tmpx ÷ 10 ) )
.

Definition prefix_digits_sum_entail_wit_4_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((m + 1 )) ((signed_last_nbits ((tmpx % ( 10 ) )) (32))) (digits_l)))) = 20)
.

Definition prefix_digits_sum_entail_wit_4_split_goal_3 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (((tmpx ÷ 10 ) = 0) -> (ExtractedDigitCount x (m + 1 ) ))
.

Definition prefix_digits_sum_entail_wit_4_split_goal_4 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (((tmpx ÷ 10 ) <> 0) -> ((m + 1 ) < 19))
.

Definition prefix_digits_sum_entail_wit_4_split_goal_5 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  ((tmpx ÷ 10 ) >= 0)
.

Definition prefix_digits_sum_entail_wit_5 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx = 0)),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (ans = 0) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (DigitPositionPower 1 power_ll ) ”
  &&  “ (AccumulatedDigitSumCorrect x m ans ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx = 0)),
  TT && emp 
|--
  “ (AccumulatedDigitSumCorrect x m 0 ) ”
  &&  “ (DigitPositionPower 1 1 ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_5_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx = 0)),
  (AccumulatedDigitSumCorrect x m 0 )
.

Definition prefix_digits_sum_entail_wit_5_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx = 0)),
  (DigitPositionPower 1 1 )
.

Definition prefix_digits_sum_entail_wit_6 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (ans = 0) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (DigitPositionPower (i + 1 ) (power_ll * 10 ) ) ”
  &&  “ (AccumulatedDigitSumCorrect x m ans ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (DigitPositionPower (i + 1 ) (power_ll * 10 ) ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_6_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  (DigitPositionPower (i + 1 ) (power_ll * 10 ) )
.

Definition prefix_digits_sum_entail_wit_7 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (AccumulatedDigitSumCorrect x m ans ) ”
  &&  “ (OuterDigitPositionPower m power_ll ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (OuterDigitPositionPower m power_ll ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_7_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (ans: Z) (tmpx: Z) (i: Z) (m: Z) (power_ll: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = 0)) (PreH5 : (tmpx = 0)) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Z) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH11 : (ExtractedDigitCount x m )) (PreH12 : (DigitPositionPower i power_ll )) (PreH13 : (AccumulatedDigitSumCorrect x m ans )) (PreH14 : (DigitDPTable dp_l )),
  (OuterDigitPositionPower m power_ll )
.

Definition prefix_digits_sum_entail_wit_8 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  EX (digits_l_2: (@list Z))  (answer_before: Z) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= (Znth i digits_l_2 0)) ”
  &&  “ ((Znth i digits_l_2 0) < 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (Znth i digits_l_2 0)) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (InnerCandidateDigitProgress dp_l i 0 answer_before ans ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before ) ”
  &&  “ (OuterDigitPositionPower i power_ll ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  TT && emp 
|--
  EX (answer_before: Z) ,
  “ (1 <= i) ”
  &&  “ (0 <= (Znth i digits_l 0)) ”
  &&  “ ((Znth i digits_l 0) < 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (Znth i digits_l 0)) ”
  &&  “ (InnerCandidateDigitProgress dp_l i 0 answer_before ans ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_9 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  EX (digits_l_2: (@list Z))  (answer_before_2: Z) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= (Znth i digits_l_2 0)) ”
  &&  “ ((Znth i digits_l_2 0) < 10) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (Znth i digits_l_2 0)) ”
  &&  “ (0 <= ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) )) ”
  &&  “ (((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (InnerCandidateDigitProgress dp_l i (j + 1 ) answer_before_2 ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ) ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before_2 ) ”
  &&  “ (OuterDigitPositionPower i power_ll ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  TT && emp 
|--
  EX (answer_before_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (Znth i digits_l 0)) ”
  &&  “ (0 <= ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) )) ”
  &&  “ (((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (InnerCandidateDigitProgress dp_l i (j + 1 ) answer_before_2 ((ans + (Znth ((i * 10 ) + j ) dp_l 0) ) % ( 1000000007 ) ) ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before_2 ) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_10 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  (IntArray.full dp 200 dp_l )
|--
  EX (digits_l_2: (@list Z)) ,
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l_2)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l_2 m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (AccumulatedDigitSumCorrect x (i - 1 ) (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) ) ”
  &&  “ (OuterDigitPositionPower (i - 1 ) (power_ll ÷ 10 ) ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l_2 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (OuterDigitPositionPower (i - 1 ) (power_ll ÷ 10 ) ) ”
  &&  “ (AccumulatedDigitSumCorrect x (i - 1 ) (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) ) ”
  &&  “ ((signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) < 1000000007) ”
  &&  “ (0 <= (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32))) ”
  &&  emp
).

Definition prefix_digits_sum_entail_wit_10_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (OuterDigitPositionPower (i - 1 ) (power_ll ÷ 10 ) )
.

Definition prefix_digits_sum_entail_wit_10_split_goal_2 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (AccumulatedDigitSumCorrect x (i - 1 ) (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) )
.

Definition prefix_digits_sum_entail_wit_10_split_goal_3 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  ((signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)) < 1000000007)
.

Definition prefix_digits_sum_entail_wit_10_split_goal_4 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j >= (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (0 <= (signed_last_nbits (((ans + (((((x % ( power_ll ) ) + 1 ) % ( 1000000007 ) ) * ((x ÷ power_ll ) % ( 10 ) ) ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) (32)))
.

Definition prefix_digits_sum_return_wit_1 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i <= 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (PrefixDigitSum x ans ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
) \/
(
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i <= 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (PrefixDigitSum x ans ) ”
  &&  emp
).

Definition prefix_digits_sum_return_wit_1_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z) (digits_l: (@list Z)) (tmpx: Z) (i: Z) (m: Z) (ans: Z) (power_ll: Z)  (PreH1 : (i <= 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Z) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH12 : (ExtractedDigitCount x m )) (PreH13 : (AccumulatedDigitSumCorrect x i ans )) (PreH14 : (OuterDigitPositionPower i power_ll )) (PreH15 : (DigitDPTable dp_l )),
  (PrefixDigitSum x ans )
.

Definition prefix_digits_sum_return_wit_2 :=
(
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z)  (PreH1 : (x < 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
|--
  “ (PrefixDigitSum x 0 ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )
) \/
(
forall (dp_l: (@list Z)) (x: Z)  (PreH1 : (x < 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  TT && emp 
|--
  “ (PrefixDigitSum x 0 ) ”
  &&  emp
).

Definition prefix_digits_sum_return_wit_2_split_goal_1 :=
forall (dp_l: (@list Z)) (x: Z)  (PreH1 : (x < 1)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l )),
  (PrefixDigitSum x 0 )
.

Definition prefix_digits_sum_partial_solve_wit_1 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (m: Z) (ans: Z) (power_ll: Z) (i: Z)  (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = 0)) (PreH5 : (ans = 0)) (PreH6 : (power_ll = 1)) (PreH7 : (0 <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Z) (digits_l)) = i)) (PreH10 : ((@Forall Z) ((@eq Z) (0)) digits_l )) (PreH11 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 i digits_l )
  **  (IntArray.undef_seg digits i 20 )
|--
  “ (i < 20) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (m = 0) ”
  &&  “ (ans = 0) ”
  &&  “ (power_ll = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 20) ”
  &&  “ (((@Zlength Z) (digits_l)) = i) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) digits_l ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (((digits + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg digits (i + 1 ) 20 )
  **  (IntArray.full dp 200 dp_l )
  **  (IntArray.seg digits 0 i digits_l )
.

Definition prefix_digits_sum_partial_solve_wit_2 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (ans: Z) (power_ll: Z) (m: Z) (tmpx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = 0)) (PreH4 : (power_ll = 1)) (PreH5 : (0 <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= 0)) (PreH8 : ((tmpx <> 0) -> (m < 19))) (PreH9 : ((tmpx = 0) -> (1 <= m))) (PreH10 : ((tmpx = 0) -> (ExtractedDigitCount x m ))) (PreH11 : (((@Zlength Z) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx )) (PreH13 : (DigitDPTable dp_l )) (PreH14 : (tmpx <> 0)),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (ans = 0) ”
  &&  “ (power_ll = 1) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (tmpx >= 0) ”
  &&  “ ((tmpx <> 0) -> (m < 19)) ”
  &&  “ ((tmpx = 0) -> (1 <= m)) ”
  &&  “ ((tmpx = 0) -> (ExtractedDigitCount x m )) ”
  &&  “ (((@Zlength Z) (digits_l)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l m tmpx ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  “ (tmpx <> 0) ”
  &&  (((digits + ((m + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits (m + 1 ) 0 20 digits_l )
  **  (IntArray.full dp 200 dp_l )
.

Definition prefix_digits_sum_partial_solve_wit_3 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (tmpx = 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= m)) (PreH6 : (m <= 19)) (PreH7 : (0 <= (Znth i digits_l 0))) (PreH8 : ((Znth i digits_l 0) < 10)) (PreH9 : (0 <= j)) (PreH10 : (j <= (Znth i digits_l 0))) (PreH11 : (0 <= ans)) (PreH12 : (ans < 1000000007)) (PreH13 : (((@Zlength Z) (digits_l)) = 20)) (PreH14 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH15 : (ExtractedDigitCount x m )) (PreH16 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH17 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH18 : (OuterDigitPositionPower i power_ll )) (PreH19 : (DigitDPTable dp_l )),
  (IntArray.full dp 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
|--
  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= (Znth i digits_l 0)) ”
  &&  “ ((Znth i digits_l 0) < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (Znth i digits_l 0)) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (InnerCandidateDigitProgress dp_l i j answer_before ans ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before ) ”
  &&  “ (OuterDigitPositionPower i power_ll ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (((digits + (i * sizeof(INT)))) # Int  |-> (Znth i digits_l 0))
  **  (IntArray.missing_i digits i 0 20 digits_l )
  **  (IntArray.full dp 200 dp_l )
.

Definition prefix_digits_sum_partial_solve_wit_4 :=
forall (dp_l: (@list Z)) (x: Z) (dp: Z) (digits: Z) (digits_l: (@list Z)) (answer_before: Z) (tmpx: Z) (i: Z) (m: Z) (j: Z) (ans: Z) (power_ll: Z)  (PreH1 : (j < (Znth i digits_l 0))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = 0)) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : (0 <= (Znth i digits_l 0))) (PreH9 : ((Znth i digits_l 0) < 10)) (PreH10 : (0 <= j)) (PreH11 : (j <= (Znth i digits_l 0))) (PreH12 : (0 <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Z) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m 0 )) (PreH16 : (ExtractedDigitCount x m )) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans )) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before )) (PreH19 : (OuterDigitPositionPower i power_ll )) (PreH20 : (DigitDPTable dp_l )),
  (IntArray.full digits 20 digits_l )
  **  (IntArray.full dp 200 dp_l )
|--
  “ (j < (Znth i digits_l 0)) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (tmpx = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (m <= 19) ”
  &&  “ (0 <= (Znth i digits_l 0)) ”
  &&  “ ((Znth i digits_l 0) < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (Znth i digits_l 0)) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1000000007) ”
  &&  “ (((@Zlength Z) (digits_l)) = 20) ”
  &&  “ (ExtractedDigitBuffer x digits_l m 0 ) ”
  &&  “ (ExtractedDigitCount x m ) ”
  &&  “ (InnerCandidateDigitProgress dp_l i j answer_before ans ) ”
  &&  “ (AccumulatedDigitSumCorrect x i answer_before ) ”
  &&  “ (OuterDigitPositionPower i power_ll ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (((dp + (((i * 10 ) + j ) * sizeof(INT)))) # Int  |-> (Znth ((i * 10 ) + j ) dp_l 0))
  **  (IntArray.missing_i dp ((i * 10 ) + j ) 0 200 dp_l )
  **  (IntArray.full digits 20 digits_l )
.

(*----- Function interval_digits_sum -----*)

Definition interval_digits_sum_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_3 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z))  (PreH1 : (DigitDPTable dp_l )) (PreH2 : (PowerTable power_l )) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)),
  ((( &( "ans1" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_4 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z))  (PreH1 : (DigitDPTable dp_l )) (PreH2 : (PowerTable power_l )) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)),
  ((( &( "ans1" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_5 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z)  (PreH1 : (PrefixDigitSum y retval )) (PreH2 : (DigitDPTable dp_l )) (PreH3 : (PowerTable power_l )) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)),
  ((( &( "ans2" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  ((( &( "ans1" ) )) # Int  |-> retval)
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((x - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x - 1 )) ”
.

Definition interval_digits_sum_safety_wit_6 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z)  (PreH1 : (PrefixDigitSum y retval )) (PreH2 : (DigitDPTable dp_l )) (PreH3 : (PowerTable power_l )) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)),
  ((( &( "ans2" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  ((( &( "ans1" ) )) # Int  |-> retval)
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition interval_digits_sum_safety_wit_7 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z)  (PreH1 : (PrefixDigitSum y retval )) (PreH2 : (DigitDPTable dp_l )) (PreH3 : (PowerTable power_l )) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)),
  ((( &( "ans2" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  ((( &( "ans1" ) )) # Int  |-> retval)
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_8 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z)  (PreH1 : (PrefixDigitSum y retval )) (PreH2 : (DigitDPTable dp_l )) (PreH3 : (PowerTable power_l )) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)),
  ((( &( "ans2" ) )) # Int  |->_)
  **  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  ((( &( "ans1" ) )) # Int  |-> retval)
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition interval_digits_sum_safety_wit_9 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ (((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) <> (INT_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition interval_digits_sum_safety_wit_10 :=
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 )) ”
) \/
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 )) ”
).

Definition interval_digits_sum_safety_wit_10_split_goal_1 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) <= INT_MAX) ”
.

Definition interval_digits_sum_safety_wit_10_split_goal_2 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((INT_MIN) <= (((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 )) ”
.

Definition interval_digits_sum_safety_wit_11 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ (((ans1 - ans2 ) <> (INT_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition interval_digits_sum_safety_wit_12 :=
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((ans1 - ans2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans1 - ans2 )) ”
) \/
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((ans1 - ans2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans1 - ans2 )) ”
).

Definition interval_digits_sum_safety_wit_12_split_goal_1 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((ans1 - ans2 ) <= INT_MAX) ”
.

Definition interval_digits_sum_safety_wit_12_split_goal_2 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ ((INT_MIN) <= (ans1 - ans2 )) ”
.

Definition interval_digits_sum_safety_wit_13 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition interval_digits_sum_safety_wit_14 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition interval_digits_sum_safety_wit_15 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "ans1" ) )) # Int  |-> ans1)
  **  ((( &( "ans2" ) )) # Int  |-> ans2)
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
|--
  “ (1000000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000007) ”
.

Definition interval_digits_sum_entail_wit_1 :=
(
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  (IntArray.undef_full ( &( "digits" ) ) 20 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
|--
  “ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  (IntArray.undef_full ( &( "digits" ) ) 20 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
|--
  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
).

Definition interval_digits_sum_entail_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  (IntArray.undef_full ( &( "digits" ) ) 20 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "dp" ) ) 200 )
|--
  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
.

Definition interval_digits_sum_entail_wit_2 :=
(
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (PrefixDigitSum (x - 1 ) retval_2 )) (PreH2 : (PrefixDigitSum y retval )) (PreH3 : (DigitDPTable dp_l )) (PreH4 : (PowerTable power_l )) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)),
  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
|--
  “ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  “ (PrefixDigitSum y retval ) ”
  &&  “ (PrefixDigitSum (x - 1 ) retval_2 ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
) \/
(
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (PrefixDigitSum (x - 1 ) retval_2 )) (PreH2 : (PrefixDigitSum y retval )) (PreH3 : (DigitDPTable dp_l )) (PreH4 : (PowerTable power_l )) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)),
  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
|--
  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
).

Definition interval_digits_sum_entail_wit_2_split_goal_spatial :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (PrefixDigitSum (x - 1 ) retval_2 )) (PreH2 : (PrefixDigitSum y retval )) (PreH3 : (DigitDPTable dp_l )) (PreH4 : (PowerTable power_l )) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)),
  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
|--
  (IntArray.undef_full ( &( "dp" ) ) 200 )
  **  (IntArray.undef_full ( &( "power" ) ) 20 )
  **  (IntArray.undef_full ( &( "digits" ) ) 20 )
.

Definition interval_digits_sum_return_wit_1 :=
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  TT && emp 
|--
  “ (IntervalDigitSum x y ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) % ( 1000000007 ) ) ) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  TT && emp 
|--
  “ (IntervalDigitSum x y ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) % ( 1000000007 ) ) ) ”
  &&  emp
).

Definition interval_digits_sum_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z) (ans1: Z) (ans2: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1 )) (PreH5 : (PrefixDigitSum (x - 1 ) ans2 )),
  (IntervalDigitSum x y ((((ans1 - ans2 ) % ( 1000000007 ) ) + 1000000007 ) % ( 1000000007 ) ) )
.

Definition interval_digits_sum_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)),
  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  (IntArray.undef_full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 )
  **  (IntArray.undef_full (( &( "power" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
.

Definition interval_digits_sum_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z))  (PreH1 : (DigitDPTable dp_l )) (PreH2 : (PowerTable power_l )) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)),
  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
|--
  “ (0 <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
.

Definition interval_digits_sum_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (dp_l: (@list Z)) (power_l: (@list Z)) (retval: Z)  (PreH1 : (PrefixDigitSum y retval )) (PreH2 : (DigitDPTable dp_l )) (PreH3 : (PowerTable power_l )) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)),
  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
|--
  “ (0 <= (x - 1 )) ”
  &&  “ ((x - 1 ) <= 1000000000000000000) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  “ (PrefixDigitSum y retval ) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  (IntArray.full (( &( "dp" ) ) + (0 * sizeof(INT))) 200 dp_l )
  **  (IntArray.undef_full (( &( "digits" ) ) + (0 * sizeof(INT))) 20 )
  **  (IntArray.full (( &( "power" ) ) + (0 * sizeof(INT))) 20 power_l )
.

Module Type VC_Correct.


Axiom proof_of_digits_sum_init_safety_wit_1 : digits_sum_init_safety_wit_1.
Axiom proof_of_digits_sum_init_safety_wit_2 : digits_sum_init_safety_wit_2.
Axiom proof_of_digits_sum_init_safety_wit_3 : digits_sum_init_safety_wit_3.
Axiom proof_of_digits_sum_init_safety_wit_4 : digits_sum_init_safety_wit_4.
Axiom proof_of_digits_sum_init_safety_wit_5 : digits_sum_init_safety_wit_5.
Axiom proof_of_digits_sum_init_safety_wit_6 : digits_sum_init_safety_wit_6.
Axiom proof_of_digits_sum_init_safety_wit_7 : digits_sum_init_safety_wit_7.
Axiom proof_of_digits_sum_init_safety_wit_8 : digits_sum_init_safety_wit_8.
Axiom proof_of_digits_sum_init_safety_wit_9 : digits_sum_init_safety_wit_9.
Axiom proof_of_digits_sum_init_safety_wit_10 : digits_sum_init_safety_wit_10.
Axiom proof_of_digits_sum_init_safety_wit_11 : digits_sum_init_safety_wit_11.
Axiom proof_of_digits_sum_init_safety_wit_12 : digits_sum_init_safety_wit_12.
Axiom proof_of_digits_sum_init_safety_wit_13 : digits_sum_init_safety_wit_13.
Axiom proof_of_digits_sum_init_safety_wit_14 : digits_sum_init_safety_wit_14.
Axiom proof_of_digits_sum_init_safety_wit_15 : digits_sum_init_safety_wit_15.
Axiom proof_of_digits_sum_init_safety_wit_16 : digits_sum_init_safety_wit_16.
Axiom proof_of_digits_sum_init_safety_wit_17 : digits_sum_init_safety_wit_17.
Axiom proof_of_digits_sum_init_safety_wit_18 : digits_sum_init_safety_wit_18.
Axiom proof_of_digits_sum_init_safety_wit_19 : digits_sum_init_safety_wit_19.
Axiom proof_of_digits_sum_init_safety_wit_20 : digits_sum_init_safety_wit_20.
Axiom proof_of_digits_sum_init_safety_wit_21 : digits_sum_init_safety_wit_21.
Axiom proof_of_digits_sum_init_safety_wit_22 : digits_sum_init_safety_wit_22.
Axiom proof_of_digits_sum_init_safety_wit_23 : digits_sum_init_safety_wit_23.
Axiom proof_of_digits_sum_init_safety_wit_24 : digits_sum_init_safety_wit_24.
Axiom proof_of_digits_sum_init_safety_wit_25 : digits_sum_init_safety_wit_25.
Axiom proof_of_digits_sum_init_safety_wit_26 : digits_sum_init_safety_wit_26.
Axiom proof_of_digits_sum_init_safety_wit_27 : digits_sum_init_safety_wit_27.
Axiom proof_of_digits_sum_init_safety_wit_28 : digits_sum_init_safety_wit_28.
Axiom proof_of_digits_sum_init_safety_wit_29 : digits_sum_init_safety_wit_29.
Axiom proof_of_digits_sum_init_safety_wit_30 : digits_sum_init_safety_wit_30.
Axiom proof_of_digits_sum_init_safety_wit_31 : digits_sum_init_safety_wit_31.
Axiom proof_of_digits_sum_init_safety_wit_32 : digits_sum_init_safety_wit_32.
Axiom proof_of_digits_sum_init_safety_wit_33 : digits_sum_init_safety_wit_33.
Axiom proof_of_digits_sum_init_safety_wit_34 : digits_sum_init_safety_wit_34.
Axiom proof_of_digits_sum_init_safety_wit_35 : digits_sum_init_safety_wit_35.
Axiom proof_of_digits_sum_init_safety_wit_36 : digits_sum_init_safety_wit_36.
Axiom proof_of_digits_sum_init_safety_wit_37 : digits_sum_init_safety_wit_37.
Axiom proof_of_digits_sum_init_safety_wit_38 : digits_sum_init_safety_wit_38.
Axiom proof_of_digits_sum_init_safety_wit_39 : digits_sum_init_safety_wit_39.
Axiom proof_of_digits_sum_init_safety_wit_40 : digits_sum_init_safety_wit_40.
Axiom proof_of_digits_sum_init_safety_wit_41 : digits_sum_init_safety_wit_41.
Axiom proof_of_digits_sum_init_safety_wit_42 : digits_sum_init_safety_wit_42.
Axiom proof_of_digits_sum_init_safety_wit_43 : digits_sum_init_safety_wit_43.
Axiom proof_of_digits_sum_init_safety_wit_44 : digits_sum_init_safety_wit_44.
Axiom proof_of_digits_sum_init_safety_wit_45 : digits_sum_init_safety_wit_45.
Axiom proof_of_digits_sum_init_safety_wit_46 : digits_sum_init_safety_wit_46.
Axiom proof_of_digits_sum_init_safety_wit_47 : digits_sum_init_safety_wit_47.
Axiom proof_of_digits_sum_init_safety_wit_48 : digits_sum_init_safety_wit_48.
Axiom proof_of_digits_sum_init_safety_wit_49 : digits_sum_init_safety_wit_49.
Axiom proof_of_digits_sum_init_safety_wit_50 : digits_sum_init_safety_wit_50.
Axiom proof_of_digits_sum_init_safety_wit_51 : digits_sum_init_safety_wit_51.
Axiom proof_of_digits_sum_init_safety_wit_52 : digits_sum_init_safety_wit_52.
Axiom proof_of_digits_sum_init_safety_wit_53 : digits_sum_init_safety_wit_53.
Axiom proof_of_digits_sum_init_safety_wit_54 : digits_sum_init_safety_wit_54.
Axiom proof_of_digits_sum_init_safety_wit_55 : digits_sum_init_safety_wit_55.
Axiom proof_of_digits_sum_init_safety_wit_56 : digits_sum_init_safety_wit_56.
Axiom proof_of_digits_sum_init_safety_wit_57 : digits_sum_init_safety_wit_57.
Axiom proof_of_digits_sum_init_safety_wit_58 : digits_sum_init_safety_wit_58.
Axiom proof_of_digits_sum_init_safety_wit_59 : digits_sum_init_safety_wit_59.
Axiom proof_of_digits_sum_init_safety_wit_60 : digits_sum_init_safety_wit_60.
Axiom proof_of_digits_sum_init_safety_wit_61 : digits_sum_init_safety_wit_61.
Axiom proof_of_digits_sum_init_safety_wit_62 : digits_sum_init_safety_wit_62.
Axiom proof_of_digits_sum_init_safety_wit_63 : digits_sum_init_safety_wit_63.
Axiom proof_of_digits_sum_init_safety_wit_64 : digits_sum_init_safety_wit_64.
Axiom proof_of_digits_sum_init_entail_wit_1 : digits_sum_init_entail_wit_1.
Axiom proof_of_digits_sum_init_entail_wit_2 : digits_sum_init_entail_wit_2.
Axiom proof_of_digits_sum_init_entail_wit_3 : digits_sum_init_entail_wit_3.
Axiom proof_of_digits_sum_init_entail_wit_4 : digits_sum_init_entail_wit_4.
Axiom proof_of_digits_sum_init_entail_wit_5 : digits_sum_init_entail_wit_5.
Axiom proof_of_digits_sum_init_entail_wit_6 : digits_sum_init_entail_wit_6.
Axiom proof_of_digits_sum_init_entail_wit_7 : digits_sum_init_entail_wit_7.
Axiom proof_of_digits_sum_init_entail_wit_8 : digits_sum_init_entail_wit_8.
Axiom proof_of_digits_sum_init_entail_wit_9 : digits_sum_init_entail_wit_9.
Axiom proof_of_digits_sum_init_entail_wit_10 : digits_sum_init_entail_wit_10.
Axiom proof_of_digits_sum_init_entail_wit_11 : digits_sum_init_entail_wit_11.
Axiom proof_of_digits_sum_init_entail_wit_12 : digits_sum_init_entail_wit_12.
Axiom proof_of_digits_sum_init_entail_wit_13 : digits_sum_init_entail_wit_13.
Axiom proof_of_digits_sum_init_entail_wit_14 : digits_sum_init_entail_wit_14.
Axiom proof_of_digits_sum_init_return_wit_1 : digits_sum_init_return_wit_1.
Axiom proof_of_digits_sum_init_partial_solve_wit_1 : digits_sum_init_partial_solve_wit_1.
Axiom proof_of_digits_sum_init_partial_solve_wit_2 : digits_sum_init_partial_solve_wit_2.
Axiom proof_of_digits_sum_init_partial_solve_wit_3 : digits_sum_init_partial_solve_wit_3.
Axiom proof_of_digits_sum_init_partial_solve_wit_4 : digits_sum_init_partial_solve_wit_4.
Axiom proof_of_digits_sum_init_partial_solve_wit_5 : digits_sum_init_partial_solve_wit_5.
Axiom proof_of_digits_sum_init_partial_solve_wit_6 : digits_sum_init_partial_solve_wit_6.
Axiom proof_of_digits_sum_init_partial_solve_wit_7 : digits_sum_init_partial_solve_wit_7.
Axiom proof_of_digits_sum_init_partial_solve_wit_8 : digits_sum_init_partial_solve_wit_8.
Axiom proof_of_digits_sum_init_partial_solve_wit_9 : digits_sum_init_partial_solve_wit_9.
Axiom proof_of_prefix_digits_sum_safety_wit_1 : prefix_digits_sum_safety_wit_1.
Axiom proof_of_prefix_digits_sum_safety_wit_2 : prefix_digits_sum_safety_wit_2.
Axiom proof_of_prefix_digits_sum_safety_wit_3 : prefix_digits_sum_safety_wit_3.
Axiom proof_of_prefix_digits_sum_safety_wit_4 : prefix_digits_sum_safety_wit_4.
Axiom proof_of_prefix_digits_sum_safety_wit_5 : prefix_digits_sum_safety_wit_5.
Axiom proof_of_prefix_digits_sum_safety_wit_6 : prefix_digits_sum_safety_wit_6.
Axiom proof_of_prefix_digits_sum_safety_wit_7 : prefix_digits_sum_safety_wit_7.
Axiom proof_of_prefix_digits_sum_safety_wit_8 : prefix_digits_sum_safety_wit_8.
Axiom proof_of_prefix_digits_sum_safety_wit_9 : prefix_digits_sum_safety_wit_9.
Axiom proof_of_prefix_digits_sum_safety_wit_10 : prefix_digits_sum_safety_wit_10.
Axiom proof_of_prefix_digits_sum_safety_wit_11 : prefix_digits_sum_safety_wit_11.
Axiom proof_of_prefix_digits_sum_safety_wit_12 : prefix_digits_sum_safety_wit_12.
Axiom proof_of_prefix_digits_sum_safety_wit_13 : prefix_digits_sum_safety_wit_13.
Axiom proof_of_prefix_digits_sum_safety_wit_14 : prefix_digits_sum_safety_wit_14.
Axiom proof_of_prefix_digits_sum_safety_wit_15 : prefix_digits_sum_safety_wit_15.
Axiom proof_of_prefix_digits_sum_safety_wit_16 : prefix_digits_sum_safety_wit_16.
Axiom proof_of_prefix_digits_sum_safety_wit_17 : prefix_digits_sum_safety_wit_17.
Axiom proof_of_prefix_digits_sum_safety_wit_18 : prefix_digits_sum_safety_wit_18.
Axiom proof_of_prefix_digits_sum_safety_wit_19 : prefix_digits_sum_safety_wit_19.
Axiom proof_of_prefix_digits_sum_safety_wit_20 : prefix_digits_sum_safety_wit_20.
Axiom proof_of_prefix_digits_sum_safety_wit_21 : prefix_digits_sum_safety_wit_21.
Axiom proof_of_prefix_digits_sum_safety_wit_22 : prefix_digits_sum_safety_wit_22.
Axiom proof_of_prefix_digits_sum_safety_wit_23 : prefix_digits_sum_safety_wit_23.
Axiom proof_of_prefix_digits_sum_safety_wit_24 : prefix_digits_sum_safety_wit_24.
Axiom proof_of_prefix_digits_sum_safety_wit_25 : prefix_digits_sum_safety_wit_25.
Axiom proof_of_prefix_digits_sum_safety_wit_26 : prefix_digits_sum_safety_wit_26.
Axiom proof_of_prefix_digits_sum_safety_wit_27 : prefix_digits_sum_safety_wit_27.
Axiom proof_of_prefix_digits_sum_safety_wit_28 : prefix_digits_sum_safety_wit_28.
Axiom proof_of_prefix_digits_sum_safety_wit_29 : prefix_digits_sum_safety_wit_29.
Axiom proof_of_prefix_digits_sum_safety_wit_30 : prefix_digits_sum_safety_wit_30.
Axiom proof_of_prefix_digits_sum_safety_wit_31 : prefix_digits_sum_safety_wit_31.
Axiom proof_of_prefix_digits_sum_safety_wit_32 : prefix_digits_sum_safety_wit_32.
Axiom proof_of_prefix_digits_sum_safety_wit_33 : prefix_digits_sum_safety_wit_33.
Axiom proof_of_prefix_digits_sum_safety_wit_34 : prefix_digits_sum_safety_wit_34.
Axiom proof_of_prefix_digits_sum_safety_wit_35 : prefix_digits_sum_safety_wit_35.
Axiom proof_of_prefix_digits_sum_safety_wit_36 : prefix_digits_sum_safety_wit_36.
Axiom proof_of_prefix_digits_sum_safety_wit_37 : prefix_digits_sum_safety_wit_37.
Axiom proof_of_prefix_digits_sum_safety_wit_38 : prefix_digits_sum_safety_wit_38.
Axiom proof_of_prefix_digits_sum_safety_wit_39 : prefix_digits_sum_safety_wit_39.
Axiom proof_of_prefix_digits_sum_safety_wit_40 : prefix_digits_sum_safety_wit_40.
Axiom proof_of_prefix_digits_sum_safety_wit_41 : prefix_digits_sum_safety_wit_41.
Axiom proof_of_prefix_digits_sum_safety_wit_42 : prefix_digits_sum_safety_wit_42.
Axiom proof_of_prefix_digits_sum_safety_wit_43 : prefix_digits_sum_safety_wit_43.
Axiom proof_of_prefix_digits_sum_safety_wit_44 : prefix_digits_sum_safety_wit_44.
Axiom proof_of_prefix_digits_sum_safety_wit_45 : prefix_digits_sum_safety_wit_45.
Axiom proof_of_prefix_digits_sum_safety_wit_46 : prefix_digits_sum_safety_wit_46.
Axiom proof_of_prefix_digits_sum_safety_wit_47 : prefix_digits_sum_safety_wit_47.
Axiom proof_of_prefix_digits_sum_safety_wit_48 : prefix_digits_sum_safety_wit_48.
Axiom proof_of_prefix_digits_sum_safety_wit_49 : prefix_digits_sum_safety_wit_49.
Axiom proof_of_prefix_digits_sum_entail_wit_1 : prefix_digits_sum_entail_wit_1.
Axiom proof_of_prefix_digits_sum_entail_wit_2 : prefix_digits_sum_entail_wit_2.
Axiom proof_of_prefix_digits_sum_entail_wit_3 : prefix_digits_sum_entail_wit_3.
Axiom proof_of_prefix_digits_sum_entail_wit_4 : prefix_digits_sum_entail_wit_4.
Axiom proof_of_prefix_digits_sum_entail_wit_5 : prefix_digits_sum_entail_wit_5.
Axiom proof_of_prefix_digits_sum_entail_wit_6 : prefix_digits_sum_entail_wit_6.
Axiom proof_of_prefix_digits_sum_entail_wit_7 : prefix_digits_sum_entail_wit_7.
Axiom proof_of_prefix_digits_sum_entail_wit_8 : prefix_digits_sum_entail_wit_8.
Axiom proof_of_prefix_digits_sum_entail_wit_9 : prefix_digits_sum_entail_wit_9.
Axiom proof_of_prefix_digits_sum_entail_wit_10 : prefix_digits_sum_entail_wit_10.
Axiom proof_of_prefix_digits_sum_return_wit_1 : prefix_digits_sum_return_wit_1.
Axiom proof_of_prefix_digits_sum_return_wit_2 : prefix_digits_sum_return_wit_2.
Axiom proof_of_prefix_digits_sum_partial_solve_wit_1 : prefix_digits_sum_partial_solve_wit_1.
Axiom proof_of_prefix_digits_sum_partial_solve_wit_2 : prefix_digits_sum_partial_solve_wit_2.
Axiom proof_of_prefix_digits_sum_partial_solve_wit_3 : prefix_digits_sum_partial_solve_wit_3.
Axiom proof_of_prefix_digits_sum_partial_solve_wit_4 : prefix_digits_sum_partial_solve_wit_4.
Axiom proof_of_interval_digits_sum_safety_wit_1 : interval_digits_sum_safety_wit_1.
Axiom proof_of_interval_digits_sum_safety_wit_2 : interval_digits_sum_safety_wit_2.
Axiom proof_of_interval_digits_sum_safety_wit_3 : interval_digits_sum_safety_wit_3.
Axiom proof_of_interval_digits_sum_safety_wit_4 : interval_digits_sum_safety_wit_4.
Axiom proof_of_interval_digits_sum_safety_wit_5 : interval_digits_sum_safety_wit_5.
Axiom proof_of_interval_digits_sum_safety_wit_6 : interval_digits_sum_safety_wit_6.
Axiom proof_of_interval_digits_sum_safety_wit_7 : interval_digits_sum_safety_wit_7.
Axiom proof_of_interval_digits_sum_safety_wit_8 : interval_digits_sum_safety_wit_8.
Axiom proof_of_interval_digits_sum_safety_wit_9 : interval_digits_sum_safety_wit_9.
Axiom proof_of_interval_digits_sum_safety_wit_10 : interval_digits_sum_safety_wit_10.
Axiom proof_of_interval_digits_sum_safety_wit_11 : interval_digits_sum_safety_wit_11.
Axiom proof_of_interval_digits_sum_safety_wit_12 : interval_digits_sum_safety_wit_12.
Axiom proof_of_interval_digits_sum_safety_wit_13 : interval_digits_sum_safety_wit_13.
Axiom proof_of_interval_digits_sum_safety_wit_14 : interval_digits_sum_safety_wit_14.
Axiom proof_of_interval_digits_sum_safety_wit_15 : interval_digits_sum_safety_wit_15.
Axiom proof_of_interval_digits_sum_entail_wit_1 : interval_digits_sum_entail_wit_1.
Axiom proof_of_interval_digits_sum_entail_wit_2 : interval_digits_sum_entail_wit_2.
Axiom proof_of_interval_digits_sum_return_wit_1 : interval_digits_sum_return_wit_1.
Axiom proof_of_interval_digits_sum_partial_solve_wit_1 : interval_digits_sum_partial_solve_wit_1.
Axiom proof_of_interval_digits_sum_partial_solve_wit_2 : interval_digits_sum_partial_solve_wit_2.
Axiom proof_of_interval_digits_sum_partial_solve_wit_3 : interval_digits_sum_partial_solve_wit_3.

End VC_Correct.
