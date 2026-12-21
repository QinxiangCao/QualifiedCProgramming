From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1052 Require Import p1052_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1052 Require Import p1052_c_program_spec.
Import p1052_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1052.p1052_lib.
Local Open Scope sac_scope.

(*----- Function min_stone_landings -----*)

Definition min_stone_landings_safety_wit_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump = max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "hits" ) )) # Int  |->_)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump = max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "hits" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (i < stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump = max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (0 <= hits)) (PreH15 : (hits <= i)) (PreH16 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (((Znth i locations 0) <> (INT_MIN)) \/ (min_jump <> (-1))) ”
  &&  “ (min_jump <> 0) ”
.

Definition min_stone_landings_safety_wit_4 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (i < stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump = max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (0 <= hits)) (PreH15 : (hits <= i)) (PreH16 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_5 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((hits + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hits + 1 )) ”
.

Definition min_stone_landings_safety_wit_6 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_7 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> (hits + 1 ))
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_stone_landings_safety_wit_8 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> (hits + 1 ))
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_9 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) <> 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_stone_landings_safety_wit_10 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) <> 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "hits" ) )) # Int  |-> hits)
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_11 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "previous" ) )) # Int  |->_)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_12 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_13 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
.

Definition min_stone_landings_safety_wit_14 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((2 * max_jump ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * max_jump )) ”
.

Definition min_stone_landings_safety_wit_15 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((min_jump * (min_jump - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (min_jump * (min_jump - 1 ) )) ”
.

Definition min_stone_landings_safety_wit_16 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ ((min_jump - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (min_jump - 1 )) ”
.

Definition min_stone_landings_safety_wit_17 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_18 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition min_stone_landings_safety_wit_19 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |-> ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_20 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "gap_limit" ) )) # Int  |-> ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_21 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  ((( &( "i" ) )) # Int  |->_)
  **  (((cost + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg cost (0 + 1 ) 9302 )
  **  ((( &( "gap_limit" ) )) # Int  |-> ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))
  **  ((( &( "end" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.full stones stone_count locations )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_stone_landings_safety_wit_22 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <= stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_23 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i <= stone_count)) (PreH23 : (end_ <= (92 * i ))) (PreH24 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_24 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i < stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "gap" ) )) # Int  |->_)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((Znth i locations 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i locations 0) - previous )) ”
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i < stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "gap" ) )) # Int  |->_)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((Znth i locations 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i locations 0) - previous )) ”
).

Definition min_stone_landings_safety_wit_24_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i < stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "gap" ) )) # Int  |->_)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((Znth i locations 0) - previous ) <= INT_MAX) ”
.

Definition min_stone_landings_safety_wit_24_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i < stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "gap" ) )) # Int  |->_)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((INT_MIN) <= ((Znth i locations 0) - previous )) ”
.

Definition min_stone_landings_safety_wit_25 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "gap" ) )) # Int  |->_)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((length - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length - previous )) ”
.

Definition min_stone_landings_safety_wit_26 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH2 : (i < stone_count)) (PreH3 : (i <= stone_count)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= (stone_count + 1 ))) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous <= length)) (PreH21 : (0 <= end_)) (PreH22 : (end_ < 9302)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (i <= stone_count)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH27 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + gap_limit ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + gap_limit )) ”
.

Definition min_stone_landings_safety_wit_27 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : ((length - previous ) > gap_limit)) (PreH2 : (i >= stone_count)) (PreH3 : (i <= stone_count)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= (stone_count + 1 ))) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous <= length)) (PreH21 : (0 <= end_)) (PreH22 : (end_ < 9302)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (i <= stone_count)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH27 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + gap_limit ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + gap_limit )) ”
.

Definition min_stone_landings_safety_wit_28 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH2 : (i < stone_count)) (PreH3 : (i <= stone_count)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= (stone_count + 1 ))) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous <= length)) (PreH21 : (0 <= end_)) (PreH22 : (end_ < 9302)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (i <= stone_count)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH27 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "gap" ) )) # Int  |-> ((Znth i locations 0) - previous ))
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + ((Znth i locations 0) - previous ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + ((Znth i locations 0) - previous ) )) ”
.

Definition min_stone_landings_safety_wit_29 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : ((length - previous ) <= gap_limit)) (PreH2 : (i >= stone_count)) (PreH3 : (i <= stone_count)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= (stone_count + 1 ))) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous <= length)) (PreH21 : (0 <= end_)) (PreH22 : (end_ < 9302)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (i <= stone_count)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH27 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + (length - previous ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + (length - previous ) )) ”
.

Definition min_stone_landings_safety_wit_30 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_31 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_32 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + ((Znth i locations 0) - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> ((Znth i locations 0) - previous ))
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_33 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + (length - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_34 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((end_ + gap_limit ) + (max_jump - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((end_ + gap_limit ) + (max_jump - 1 ) )) ”
.

Definition min_stone_landings_safety_wit_35 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((max_jump - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_jump - 1 )) ”
.

Definition min_stone_landings_safety_wit_36 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_37 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + (length - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((end_ + (length - previous ) ) + (max_jump - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((end_ + (length - previous ) ) + (max_jump - 1 ) )) ”
.

Definition min_stone_landings_safety_wit_38 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + (length - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((max_jump - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_jump - 1 )) ”
.

Definition min_stone_landings_safety_wit_39 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "target" ) )) # Int  |-> (end_ + (length - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_40 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> ((end_ + gap_limit ) + (max_jump - 1 ) ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition min_stone_landings_safety_wit_41 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> ((end_ + gap_limit ) + (max_jump - 1 ) ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_42 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> ((end_ + (length - previous ) ) + (max_jump - 1 ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition min_stone_landings_safety_wit_43 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> ((end_ + (length - previous ) ) + (max_jump - 1 ) ))
  **  ((( &( "gap" ) )) # Int  |-> (length - previous ))
  **  ((( &( "site" ) )) # Int  |-> length)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_44 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition min_stone_landings_safety_wit_45 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (end_ + gap_limit ))
  **  ((( &( "gap" ) )) # Int  |-> gap_limit)
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_46 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (end_ + ((Znth i locations 0) - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> ((Znth i locations 0) - previous ))
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition min_stone_landings_safety_wit_47 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (end_ + ((Znth i locations 0) - previous ) ))
  **  ((( &( "gap" ) )) # Int  |-> ((Znth i locations 0) - previous ))
  **  (IntArray.full stones stone_count locations )
  **  ((( &( "site" ) )) # Int  |-> (Znth i locations 0))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_48 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition min_stone_landings_safety_wit_49 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition min_stone_landings_safety_wit_50 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (jump <= position)) (PreH2 : (jump <= max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i < stone_count)) (PreH30 : (target <= (92 * (i + 1 ) ))) (PreH31 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((position - jump ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position - jump )) ”
.

Definition min_stone_landings_safety_wit_51 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (jump <= position)) (PreH2 : (jump <= max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((position - jump ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position - jump )) ”
.

Definition min_stone_landings_safety_wit_52 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((jump + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (jump + 1 )) ”
.

Definition min_stone_landings_safety_wit_53 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_54 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((jump + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (jump + 1 )) ”
.

Definition min_stone_landings_safety_wit_55 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_56 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((jump + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (jump + 1 )) ”
.

Definition min_stone_landings_safety_wit_57 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_58 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((jump + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (jump + 1 )) ”
.

Definition min_stone_landings_safety_wit_59 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "jump" ) )) # Int  |-> jump)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_60 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i < stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_61 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i < stone_count)) (PreH30 : (target <= (92 * (i + 1 ) ))) (PreH31 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_62 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_63 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i < stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ False ”
.

Definition min_stone_landings_safety_wit_64 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position = target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition min_stone_landings_safety_wit_65 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position = target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition min_stone_landings_safety_wit_66 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((best + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + 1 )) ”
.

Definition min_stone_landings_safety_wit_67 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_68 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((best + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + 1 )) ”
.

Definition min_stone_landings_safety_wit_69 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_70 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_71 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_72 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_73 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_74 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_75 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_76 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_77 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_78 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_79 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_80 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_81 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_82 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_83 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_84 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_85 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "site" ) )) # Int  |-> site)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full stones stone_count locations )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_86 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> site)
  **  ((( &( "end" ) )) # Int  |-> target)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_stone_landings_safety_wit_87 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> site)
  **  ((( &( "end" ) )) # Int  |-> target)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_88 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> site)
  **  ((( &( "end" ) )) # Int  |-> target)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_stone_landings_safety_wit_89 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> site)
  **  ((( &( "end" ) )) # Int  |-> target)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_90 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition min_stone_landings_safety_wit_91 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 101)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (((end_ - max_jump ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((end_ - max_jump ) + 1 )) ”
.

Definition min_stone_landings_safety_wit_92 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 101)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((end_ - max_jump ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ - max_jump )) ”
.

Definition min_stone_landings_safety_wit_93 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 101)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_94 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "answer" ) )) # Int  |-> (Znth (position - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_95 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "answer" ) )) # Int  |-> (Znth (position - 0 ) table 0))
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_safety_wit_96 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) >= answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_stone_landings_safety_wit_97 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) >= answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "min_jump" ) )) # Int  |-> min_jump)
  **  ((( &( "max_jump" ) )) # Int  |-> max_jump)
  **  ((( &( "stone_count" ) )) # Int  |-> stone_count)
  **  ((( &( "gap_limit" ) )) # Int  |-> gap_limit)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_stone_landings_entail_wit_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump = max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump = max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (FixedJumpHits (((@sublist Z) (0) (0) (locations))) (min_jump))) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z)  (PreH1 : (min_jump = max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  TT && emp 
|--
  “ (0 = (FixedJumpHits (((@sublist Z) (0) (0) (locations))) (min_jump))) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z)  (PreH1 : (min_jump = max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  (0 = (FixedJumpHits (((@sublist Z) (0) (0) (locations))) (min_jump)))
.

Definition min_stone_landings_entail_wit_2_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump = max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (0 <= (hits + 1 )) ”
  &&  “ ((hits + 1 ) <= (i + 1 )) ”
  &&  “ ((hits + 1 ) = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump))) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  TT && emp 
|--
  “ ((hits + 1 ) = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump))) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_2_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) = 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  ((hits + 1 ) = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump)))
.

Definition min_stone_landings_entail_wit_2_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) <> 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump = max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (0 <= hits) ”
  &&  “ (hits <= (i + 1 )) ”
  &&  “ (hits = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump))) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) <> 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  TT && emp 
|--
  “ (hits = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump))) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_2_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (i: Z) (hits: Z)  (PreH1 : (((Znth i locations 0) % ( min_jump ) ) <> 0)) (PreH2 : (i < stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump = max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (0 <= hits)) (PreH16 : (hits <= i)) (PreH17 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (hits = (FixedJumpHits (((@sublist Z) (0) ((i + 1 )) (locations))) (min_jump)))
.

Definition min_stone_landings_entail_wit_3 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  (((cost + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg cost (0 + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) <= 92) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= length) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 9302) ”
  &&  “ (0 = ((@Znth Z) (0) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (0 <= stone_count) ”
  &&  “ (0 <= (92 * 0 )) ”
  &&  “ (0 = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (0))) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) table min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (0 + 1 ) table )
  **  (IntArray.undef_seg cost (0 + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (cost: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (min_jump <> max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump <= max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  (((cost + (0 * sizeof(INT)))) # Int  |-> 0)
|--
  EX (table: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (1 <= ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) <= 92) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= length) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 9302) ”
  &&  “ (0 = ((@Znth Z) (0) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (0 <= stone_count) ”
  &&  “ (0 <= (92 * 0 )) ”
  &&  “ (0 = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (0))) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) table min_jump max_jump ) ”
  &&  (IntArray.seg cost 0 (0 + 1 ) table )
).

Definition min_stone_landings_entail_wit_4_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < length) ”
  &&  “ (length <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (length = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap_limit = (Z.min (gap_limit) ((length - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < ((end_ + gap_limit ) + (max_jump - 1 ) )) ”
  &&  “ (((end_ + gap_limit ) + (max_jump - 1 ) ) < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= ((end_ + gap_limit ) + (max_jump - 1 ) )) ”
  &&  “ (((end_ + gap_limit ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= (((end_ + gap_limit ) + (max_jump - 1 ) ) + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (((end_ + ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((length - previous )))) ”
  &&  “ (length = ((@Znth Z) ((stone_count + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_4_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (((end_ + ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((stone_count + 1 ))) + max_jump ) - 1 ))
.

Definition min_stone_landings_entail_wit_4_1_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((length - previous ))))
.

Definition min_stone_landings_entail_wit_4_1_split_goal_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) > gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (length = ((@Znth Z) ((stone_count + 1 )) ((RiverEvents (locations) (length))) (0)))
.

Definition min_stone_landings_entail_wit_4_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < length) ”
  &&  “ (length <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (length = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((length - previous ) = (Z.min (gap_limit) ((length - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < ((end_ + (length - previous ) ) + (max_jump - 1 ) )) ”
  &&  “ (((end_ + (length - previous ) ) + (max_jump - 1 ) ) < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= ((end_ + (length - previous ) ) + (max_jump - 1 ) )) ”
  &&  “ (((end_ + (length - previous ) ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= (((end_ + (length - previous ) ) + (max_jump - 1 ) ) + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (((end_ + (length - previous ) ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (max_jump <= ((end_ + (length - previous ) ) + (max_jump - 1 ) )) ”
  &&  “ ((length - previous ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((length - previous )))) ”
  &&  “ (length = ((@Znth Z) ((stone_count + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (previous < length) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_4_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (((end_ + (length - previous ) ) + (max_jump - 1 ) ) = (((CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((stone_count + 1 ))) + max_jump ) - 1 ))
.

Definition min_stone_landings_entail_wit_4_2_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (max_jump <= ((end_ + (length - previous ) ) + (max_jump - 1 ) ))
.

Definition min_stone_landings_entail_wit_4_2_split_goal_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((length - previous ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((length - previous ))))
.

Definition min_stone_landings_entail_wit_4_2_split_goal_4 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (length = ((@Znth Z) ((stone_count + 1 )) ((RiverEvents (locations) (length))) (0)))
.

Definition min_stone_landings_entail_wit_4_2_split_goal_5 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i = stone_count)) (PreH2 : ((length - previous ) <= gap_limit)) (PreH3 : (i >= stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (previous < length)
.

Definition min_stone_landings_entail_wit_4_3 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < (Znth i locations 0)) ”
  &&  “ ((Znth i locations 0) <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap_limit = (Z.min (gap_limit) (((Znth i locations 0) - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < (end_ + gap_limit )) ”
  &&  “ ((end_ + gap_limit ) < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ ((end_ + gap_limit ) <= (92 * (i + 1 ) )) ”
  &&  “ ((end_ + gap_limit ) = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= ((end_ + gap_limit ) + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ ((end_ + ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) ) = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((i + 1 )))) ”
  &&  “ (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (((Znth i locations 0) - previous )))) ”
  &&  “ ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((Znth i locations 0) <= length) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_4_3_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((end_ + ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) ) = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((i + 1 ))))
.

Definition min_stone_landings_entail_wit_4_3_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (((Znth i locations 0) - previous ))))
.

Definition min_stone_landings_entail_wit_4_3_split_goal_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))
.

Definition min_stone_landings_entail_wit_4_3_split_goal_4 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) > gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((Znth i locations 0) <= length)
.

Definition min_stone_landings_entail_wit_4_4 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < (Znth i locations 0)) ”
  &&  “ ((Znth i locations 0) <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (((Znth i locations 0) - previous ) = (Z.min (gap_limit) (((Znth i locations 0) - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < (end_ + ((Znth i locations 0) - previous ) )) ”
  &&  “ ((end_ + ((Znth i locations 0) - previous ) ) < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ ((end_ + ((Znth i locations 0) - previous ) ) <= (92 * (i + 1 ) )) ”
  &&  “ ((end_ + ((Znth i locations 0) - previous ) ) = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= ((end_ + ((Znth i locations 0) - previous ) ) + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ ((end_ + 1 ) <= ((end_ + ((Znth i locations 0) - previous ) ) + 1 )) ”
  &&  “ ((end_ + ((Znth i locations 0) - previous ) ) = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((i + 1 )))) ”
  &&  “ (end_ < (end_ + ((Znth i locations 0) - previous ) )) ”
  &&  “ (((Znth i locations 0) - previous ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (((Znth i locations 0) - previous )))) ”
  &&  “ ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((Znth i locations 0) <= length) ”
  &&  “ (previous < (Znth i locations 0)) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_4_4_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((end_ + 1 ) <= ((end_ + ((Znth i locations 0) - previous ) ) + 1 ))
.

Definition min_stone_landings_entail_wit_4_4_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((end_ + ((Znth i locations 0) - previous ) ) = (CompactCoordinate ((RiverEvents (locations) (length))) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ((i + 1 ))))
.

Definition min_stone_landings_entail_wit_4_4_split_goal_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (end_ < (end_ + ((Znth i locations 0) - previous ) ))
.

Definition min_stone_landings_entail_wit_4_4_split_goal_4 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (((Znth i locations 0) - previous ) = (Z.min (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) (((Znth i locations 0) - previous ))))
.

Definition min_stone_landings_entail_wit_4_4_split_goal_5 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((Znth i locations 0) = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))
.

Definition min_stone_landings_entail_wit_4_4_split_goal_6 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  ((Znth i locations 0) <= length)
.

Definition min_stone_landings_entail_wit_4_4_split_goal_7 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i <> stone_count)) (PreH2 : (((Znth i locations 0) - previous ) <= gap_limit)) (PreH3 : (i < stone_count)) (PreH4 : (i <= stone_count)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= (stone_count + 1 ))) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous <= length)) (PreH22 : (0 <= end_)) (PreH23 : (end_ < 9302)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (i <= stone_count)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (previous < (Znth i locations 0))
.

Definition min_stone_landings_entail_wit_5_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= min_jump) ”
  &&  “ (min_jump <= (max_jump + 1 )) ”
  &&  “ (0 <= 101) ”
  &&  “ (101 <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump min_jump 101 ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump min_jump 101 ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_5_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump min_jump 101 )
.

Definition min_stone_landings_entail_wit_5_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= min_jump) ”
  &&  “ (min_jump <= (max_jump + 1 )) ”
  &&  “ (0 <= 101) ”
  &&  “ (101 <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump min_jump 101 ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump min_jump 101 ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_5_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position <= target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump min_jump 101 )
.

Definition min_stone_landings_entail_wit_6_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= (jump + 1 )) ”
  &&  “ ((jump + 1 ) <= (max_jump + 1 )) ”
  &&  “ (0 <= (Znth ((position - jump ) - 0 ) table 0)) ”
  &&  “ ((Znth ((position - jump ) - 0 ) table 0) <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) ) ”
  &&  “ (0 <= (Znth ((position - jump ) - 0 ) table 0)) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_6_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) )
.

Definition min_stone_landings_entail_wit_6_1_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (0 <= (Znth ((position - jump ) - 0 ) table 0))
.

Definition min_stone_landings_entail_wit_6_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= (jump + 1 )) ”
  &&  “ ((jump + 1 ) <= (max_jump + 1 )) ”
  &&  “ (0 <= (Znth ((position - jump ) - 0 ) table 0)) ”
  &&  “ ((Znth ((position - jump ) - 0 ) table 0) <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) ) ”
  &&  “ (0 <= (Znth ((position - jump ) - 0 ) table 0)) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_6_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump (jump + 1 ) (Znth ((position - jump ) - 0 ) table 0) )
.

Definition min_stone_landings_entail_wit_6_2_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) < best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (0 <= (Znth ((position - jump ) - 0 ) table 0))
.

Definition min_stone_landings_entail_wit_6_3 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= (jump + 1 )) ”
  &&  “ ((jump + 1 ) <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump (jump + 1 ) best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump (jump + 1 ) best ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_6_3_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump (jump + 1 ) best )
.

Definition min_stone_landings_entail_wit_6_4 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= (jump + 1 )) ”
  &&  “ ((jump + 1 ) <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table_2 position min_jump (jump + 1 ) best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table_2 )
  **  (IntArray.undef_seg cost position 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (JumpMinimum table position min_jump (jump + 1 ) best ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_6_4_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : ((Znth ((position - jump ) - 0 ) table 0) >= best)) (PreH2 : (jump <= position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (JumpMinimum table position min_jump (jump + 1 ) best )
.

Definition min_stone_landings_entail_wit_7_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) ((best + 1 )) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_3 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_3_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_4 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_4_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_5 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_5_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_6 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_6_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_7 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (101) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_7_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (101) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_7_8 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (position + 1 ) ((@app Z) (table) (((@cons Z) (best) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (target + 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (position + 1 ) table_2 )
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (101) ((@nil Z))))) min_jump max_jump ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_7_8_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (LandingTable (CompactStones (locations) (length) (((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) ((@app Z) (table) (((@cons Z) (101) ((@nil Z))))) min_jump max_jump )
.

Definition min_stone_landings_entail_wit_8_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= site) ”
  &&  “ (site <= length) ”
  &&  “ (0 <= target) ”
  &&  “ (target < 9302) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((i + 1 ) = (stone_count + 1 )) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (target + 1 ) table_2 )
  **  (IntArray.undef_seg cost (target + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i = stone_count)) (PreH29 : (max_jump <= target)) (PreH30 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= site) ”
  &&  “ (site <= length) ”
  &&  “ (0 <= target) ”
  &&  “ (target < 9302) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((i + 1 ) = (stone_count + 1 )) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.seg cost 0 (target + 1 ) table_2 )
).

Definition min_stone_landings_entail_wit_8_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= site) ”
  &&  “ (site <= length) ”
  &&  “ (0 <= target) ”
  &&  “ (target < 9302) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((i + 1 ) <= stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (target + 1 ) table_2 )
  **  (IntArray.undef_seg cost (target + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z)  (PreH1 : (position > target)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous < site)) (PreH19 : (site <= length)) (PreH20 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH21 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH23 : (0 <= end_)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ < target)) (PreH26 : (target < 9302)) (PreH27 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH28 : (i < stone_count)) (PreH29 : (target <= (92 * (i + 1 ) ))) (PreH30 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH31 : ((end_ + 1 ) <= position)) (PreH32 : (position <= (target + 1 ))) (PreH33 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 position table )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= site) ”
  &&  “ (site <= length) ”
  &&  “ (0 <= target) ”
  &&  “ (target < 9302) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ ((i + 1 ) <= stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.seg cost 0 (target + 1 ) table_2 )
).

Definition min_stone_landings_entail_wit_9 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (previous = length) ”
  &&  “ (max_jump <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= ((end_ - max_jump ) + 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= (end_ + 1 )) ”
  &&  “ (0 <= 101) ”
  &&  “ (101 <= 101) ”
  &&  “ (WindowMinimum table_2 ((end_ - max_jump ) + 1 ) ((end_ - max_jump ) + 1 ) 101 ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (WindowMinimum table ((end_ - max_jump ) + 1 ) ((end_ - max_jump ) + 1 ) 101 ) ”
  &&  “ (previous = length) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_9_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (WindowMinimum table ((end_ - max_jump ) + 1 ) ((end_ - max_jump ) + 1 ) 101 )
.

Definition min_stone_landings_entail_wit_9_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i > stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= (stone_count + 1 ))) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH15 : (1 <= gap_limit)) (PreH16 : (gap_limit <= 92)) (PreH17 : (0 <= previous)) (PreH18 : (previous <= length)) (PreH19 : (0 <= end_)) (PreH20 : (end_ < 9302)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (i = (stone_count + 1 ))) (PreH23 : (max_jump <= end_)) (PreH24 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)) + max_jump ) - 1 ))) (PreH25 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (previous = length)
.

Definition min_stone_landings_entail_wit_10_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (previous = length) ”
  &&  “ (max_jump <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (end_ + 1 )) ”
  &&  “ (0 <= (Znth (position - 0 ) table 0)) ”
  &&  “ ((Znth (position - 0 ) table 0) <= 101) ”
  &&  “ (WindowMinimum table_2 ((end_ - max_jump ) + 1 ) (position + 1 ) (Znth (position - 0 ) table 0) ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (WindowMinimum table ((end_ - max_jump ) + 1 ) (position + 1 ) (Znth (position - 0 ) table 0) ) ”
  &&  “ (0 <= (Znth (position - 0 ) table 0)) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_10_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (WindowMinimum table ((end_ - max_jump ) + 1 ) (position + 1 ) (Znth (position - 0 ) table 0) )
.

Definition min_stone_landings_entail_wit_10_1_split_goal_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (0 <= (Znth (position - 0 ) table 0))
.

Definition min_stone_landings_entail_wit_10_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) >= answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (previous = length) ”
  &&  “ (max_jump <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= (end_ + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 101) ”
  &&  “ (WindowMinimum table_2 ((end_ - max_jump ) + 1 ) (position + 1 ) answer ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table_2 min_jump max_jump ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table_2 )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) >= answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (WindowMinimum table ((end_ - max_jump ) + 1 ) (position + 1 ) answer ) ”
  &&  emp
).

Definition min_stone_landings_entail_wit_10_2_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) >= answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (WindowMinimum table ((end_ - max_jump ) + 1 ) (position + 1 ) answer )
.

Definition min_stone_landings_return_wit_1 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : (position > end_)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH12 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH13 : (previous = length)) (PreH14 : (max_jump <= end_)) (PreH15 : (end_ < 9302)) (PreH16 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH17 : (((end_ - max_jump ) + 1 ) <= position)) (PreH18 : (position <= (end_ + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 101)) (PreH21 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH22 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  EX (written: Z)  (table_2: (@list Z)) ,
  “ (MinimumStoneLandings locations length min_jump max_jump answer ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 9302) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 written table_2 )
  **  (IntArray.undef_seg cost written 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : (position > end_)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH12 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH13 : (previous = length)) (PreH14 : (max_jump <= end_)) (PreH15 : (end_ < 9302)) (PreH16 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH17 : (((end_ - max_jump ) + 1 ) <= position)) (PreH18 : (position <= (end_ + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 101)) (PreH21 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH22 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  TT && emp 
|--
  “ (MinimumStoneLandings locations length min_jump max_jump answer ) ”
  &&  emp
).

Definition min_stone_landings_return_wit_1_split_goal_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : (position > end_)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH12 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH13 : (previous = length)) (PreH14 : (max_jump <= end_)) (PreH15 : (end_ < 9302)) (PreH16 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH17 : (((end_ - max_jump ) + 1 ) <= position)) (PreH18 : (position <= (end_ + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 101)) (PreH21 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH22 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (MinimumStoneLandings locations length min_jump max_jump answer )
.

Definition min_stone_landings_return_wit_2 :=
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump = max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (0 <= hits)) (PreH15 : (hits <= i)) (PreH16 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  EX (written: Z)  (table: (@list Z)) ,
  “ (MinimumStoneLandings locations length min_jump max_jump hits ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 9302) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 written table )
  **  (IntArray.undef_seg cost written 9302 )
) \/
(
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump = max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (0 <= hits)) (PreH15 : (hits <= i)) (PreH16 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.undef_seg cost 0 9302 )
|--
  EX (written: Z)  (table: (@list Z)) ,
  “ (MinimumStoneLandings locations length min_jump max_jump hits ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 9302) ”
  &&  (IntArray.seg cost 0 written table )
  **  (IntArray.undef_seg cost written 9302 )
).

Definition min_stone_landings_partial_solve_wit_1 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (i: Z) (hits: Z)  (PreH1 : (i < stone_count)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump = max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i <= stone_count)) (PreH11 : (mono_inc locations )) (PreH12 : ((@Forall Z) (Z.le (1)) locations )) (PreH13 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH14 : (0 <= hits)) (PreH15 : (hits <= i)) (PreH16 : (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump)))),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (i < stone_count) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump = max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (0 <= hits) ”
  &&  “ (hits <= i) ”
  &&  “ (hits = (FixedJumpHits (((@sublist Z) (0) (i) (locations))) (min_jump))) ”
  &&  (((stones + (i * sizeof(INT)))) # Int  |-> (Znth i locations 0))
  **  (IntArray.missing_i stones i 0 stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
.

Definition min_stone_landings_partial_solve_wit_2 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z)  (PreH1 : (min_jump <> max_jump)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump <= max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )
|--
  “ (min_jump <> max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump <= max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  (((cost + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (0 + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
.

Definition min_stone_landings_partial_solve_wit_3 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (end_: Z)  (PreH1 : (i < stone_count)) (PreH2 : (i <= stone_count)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= (stone_count + 1 ))) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous <= length)) (PreH20 : (0 <= end_)) (PreH21 : (end_ < 9302)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (i <= stone_count)) (PreH24 : (end_ <= (92 * i ))) (PreH25 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH26 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (i < stone_count) ”
  &&  “ (i <= stone_count) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (stone_count + 1 )) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous <= length) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (i <= stone_count) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((stones + (i * sizeof(INT)))) # Int  |-> (Znth i locations 0))
  **  (IntArray.missing_i stones i 0 stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
.

Definition min_stone_landings_partial_solve_wit_4 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (jump <= position)) (PreH2 : (jump <= max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i < stone_count)) (PreH30 : (target <= (92 * (i + 1 ) ))) (PreH31 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (jump <= position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + ((position - jump ) * sizeof(INT)))) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.missing_i cost (position - jump ) 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
.

Definition min_stone_landings_partial_solve_wit_5 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (jump <= position)) (PreH2 : (jump <= max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (jump <= position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + ((position - jump ) * sizeof(INT)))) # Int  |-> (Znth ((position - jump ) - 0 ) table 0))
  **  (IntArray.missing_i cost (position - jump ) 0 position table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost position 9302 )
.

Definition min_stone_landings_partial_solve_wit_6 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (best <> 101) ”
  &&  “ (position = target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_7 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best <> 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (best <> 101) ”
  &&  “ (position = target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_8 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > position)) (PreH4 : (jump <= max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (position <> target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_9 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (position <> target)) (PreH2 : (i < stone_count)) (PreH3 : (jump > max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i < stone_count)) (PreH31 : (target <= (92 * (i + 1 ) ))) (PreH32 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (position <> target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_10 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > max_jump)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= stone_count)) (PreH12 : (mono_inc locations )) (PreH13 : ((@Forall Z) (Z.le (1)) locations )) (PreH14 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH15 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH16 : (1 <= gap_limit)) (PreH17 : (gap_limit <= 92)) (PreH18 : (0 <= previous)) (PreH19 : (previous < site)) (PreH20 : (site <= length)) (PreH21 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH22 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH24 : (0 <= end_)) (PreH25 : (end_ <= (92 * i ))) (PreH26 : (end_ < target)) (PreH27 : (target < 9302)) (PreH28 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH29 : (i = stone_count)) (PreH30 : (max_jump <= target)) (PreH31 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH32 : ((end_ + 1 ) <= position)) (PreH33 : (position <= target)) (PreH34 : (min_jump <= jump)) (PreH35 : (jump <= (max_jump + 1 ))) (PreH36 : (0 <= best)) (PreH37 : (best <= 101)) (PreH38 : (JumpMinimum table position min_jump jump best )) (PreH39 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (i >= stone_count) ”
  &&  “ (jump > max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_11 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (i >= stone_count)) (PreH2 : (jump > position)) (PreH3 : (jump <= max_jump)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000000)) (PreH6 : (1 <= min_jump)) (PreH7 : (min_jump < max_jump)) (PreH8 : (max_jump <= 10)) (PreH9 : (1 <= stone_count)) (PreH10 : (stone_count <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= stone_count)) (PreH13 : (mono_inc locations )) (PreH14 : ((@Forall Z) (Z.le (1)) locations )) (PreH15 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH16 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH17 : (1 <= gap_limit)) (PreH18 : (gap_limit <= 92)) (PreH19 : (0 <= previous)) (PreH20 : (previous < site)) (PreH21 : (site <= length)) (PreH22 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH23 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH25 : (0 <= end_)) (PreH26 : (end_ <= (92 * i ))) (PreH27 : (end_ < target)) (PreH28 : (target < 9302)) (PreH29 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH30 : (i = stone_count)) (PreH31 : (max_jump <= target)) (PreH32 : (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 ))) (PreH33 : ((end_ + 1 ) <= position)) (PreH34 : (position <= target)) (PreH35 : (min_jump <= jump)) (PreH36 : (jump <= (max_jump + 1 ))) (PreH37 : (0 <= best)) (PreH38 : (best <= 101)) (PreH39 : (JumpMinimum table position min_jump jump best )) (PreH40 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (i >= stone_count) ”
  &&  “ (jump > position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i = stone_count) ”
  &&  “ (max_jump <= target) ”
  &&  “ (target = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))) + max_jump ) - 1 )) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_12 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > max_jump)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : (1 <= min_jump)) (PreH8 : (min_jump < max_jump)) (PreH9 : (max_jump <= 10)) (PreH10 : (1 <= stone_count)) (PreH11 : (stone_count <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= stone_count)) (PreH14 : (mono_inc locations )) (PreH15 : ((@Forall Z) (Z.le (1)) locations )) (PreH16 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH17 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH18 : (1 <= gap_limit)) (PreH19 : (gap_limit <= 92)) (PreH20 : (0 <= previous)) (PreH21 : (previous < site)) (PreH22 : (site <= length)) (PreH23 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH24 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH26 : (0 <= end_)) (PreH27 : (end_ <= (92 * i ))) (PreH28 : (end_ < target)) (PreH29 : (target < 9302)) (PreH30 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH31 : (i < stone_count)) (PreH32 : (target <= (92 * (i + 1 ) ))) (PreH33 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH34 : ((end_ + 1 ) <= position)) (PreH35 : (position <= target)) (PreH36 : (min_jump <= jump)) (PreH37 : (jump <= (max_jump + 1 ))) (PreH38 : (0 <= best)) (PreH39 : (best <= 101)) (PreH40 : (JumpMinimum table position min_jump jump best )) (PreH41 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (best = 101) ”
  &&  “ (position = target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_13 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (i: Z) (gap_limit: Z) (previous: Z) (site: Z) (gap: Z) (end_: Z) (target: Z) (position: Z) (jump: Z) (best: Z)  (PreH1 : (best = 101)) (PreH2 : (position = target)) (PreH3 : (i < stone_count)) (PreH4 : (jump > position)) (PreH5 : (jump <= max_jump)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : (1 <= min_jump)) (PreH9 : (min_jump < max_jump)) (PreH10 : (max_jump <= 10)) (PreH11 : (1 <= stone_count)) (PreH12 : (stone_count <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= stone_count)) (PreH15 : (mono_inc locations )) (PreH16 : ((@Forall Z) (Z.le (1)) locations )) (PreH17 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH18 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH19 : (1 <= gap_limit)) (PreH20 : (gap_limit <= 92)) (PreH21 : (0 <= previous)) (PreH22 : (previous < site)) (PreH23 : (site <= length)) (PreH24 : (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0)))) (PreH25 : (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0)))) (PreH26 : (gap = (Z.min (gap_limit) ((site - previous ))))) (PreH27 : (0 <= end_)) (PreH28 : (end_ <= (92 * i ))) (PreH29 : (end_ < target)) (PreH30 : (target < 9302)) (PreH31 : (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i)))) (PreH32 : (i < stone_count)) (PreH33 : (target <= (92 * (i + 1 ) ))) (PreH34 : (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 ))))) (PreH35 : ((end_ + 1 ) <= position)) (PreH36 : (position <= target)) (PreH37 : (min_jump <= jump)) (PreH38 : (jump <= (max_jump + 1 ))) (PreH39 : (0 <= best)) (PreH40 : (best <= 101)) (PreH41 : (JumpMinimum table position min_jump jump best )) (PreH42 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
  **  (IntArray.undef_seg cost position 9302 )
|--
  “ (best = 101) ”
  &&  “ (position = target) ”
  &&  “ (i < stone_count) ”
  &&  “ (jump > position) ”
  &&  “ (jump <= max_jump) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= stone_count) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (1 <= gap_limit) ”
  &&  “ (gap_limit <= 92) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous < site) ”
  &&  “ (site <= length) ”
  &&  “ (previous = ((@Znth Z) (i) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (site = ((@Znth Z) ((i + 1 )) ((RiverEvents (locations) (length))) (0))) ”
  &&  “ (gap = (Z.min (gap_limit) ((site - previous )))) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= (92 * i )) ”
  &&  “ (end_ < target) ”
  &&  “ (target < 9302) ”
  &&  “ (end_ = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) (i))) ”
  &&  “ (i < stone_count) ”
  &&  “ (target <= (92 * (i + 1 ) )) ”
  &&  “ (target = (CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((i + 1 )))) ”
  &&  “ ((end_ + 1 ) <= position) ”
  &&  “ (position <= target) ”
  &&  “ (min_jump <= jump) ”
  &&  “ (jump <= (max_jump + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 101) ”
  &&  “ (JumpMinimum table position min_jump jump best ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (position + 1 ) 9302 )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 position table )
.

Definition min_stone_landings_partial_solve_wit_14 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : (position <= end_)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000000)) (PreH4 : (1 <= min_jump)) (PreH5 : (min_jump < max_jump)) (PreH6 : (max_jump <= 10)) (PreH7 : (1 <= stone_count)) (PreH8 : (stone_count <= 100)) (PreH9 : (mono_inc locations )) (PreH10 : ((@Forall Z) (Z.le (1)) locations )) (PreH11 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH12 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH13 : (previous = length)) (PreH14 : (max_jump <= end_)) (PreH15 : (end_ < 9302)) (PreH16 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH17 : (((end_ - max_jump ) + 1 ) <= position)) (PreH18 : (position <= (end_ + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 101)) (PreH21 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH22 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ (position <= end_) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (previous = length) ”
  &&  “ (max_jump <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= position) ”
  &&  “ (position <= (end_ + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 101) ”
  &&  “ (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |-> (Znth (position - 0 ) table 0))
  **  (IntArray.missing_i cost position 0 (end_ + 1 ) table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
.

Definition min_stone_landings_partial_solve_wit_15 :=
forall (locations: (@list Z)) (length: Z) (min_jump: Z) (max_jump: Z) (stone_count: Z) (stones: Z) (cost: Z) (table: (@list Z)) (gap_limit: Z) (previous: Z) (end_: Z) (position: Z) (answer: Z)  (PreH1 : ((Znth (position - 0 ) table 0) < answer)) (PreH2 : (position <= end_)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000000)) (PreH5 : (1 <= min_jump)) (PreH6 : (min_jump < max_jump)) (PreH7 : (max_jump <= 10)) (PreH8 : (1 <= stone_count)) (PreH9 : (stone_count <= 100)) (PreH10 : (mono_inc locations )) (PreH11 : ((@Forall Z) (Z.le (1)) locations )) (PreH12 : ((@Forall Z) (Z.ge ((length - 1 ))) locations )) (PreH13 : (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) ))) (PreH14 : (previous = length)) (PreH15 : (max_jump <= end_)) (PreH16 : (end_ < 9302)) (PreH17 : (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 ))) (PreH18 : (((end_ - max_jump ) + 1 ) <= position)) (PreH19 : (position <= (end_ + 1 ))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 101)) (PreH22 : (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer )) (PreH23 : (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump )),
  (IntArray.seg cost 0 (end_ + 1 ) table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
|--
  “ ((Znth (position - 0 ) table 0) < answer) ”
  &&  “ (position <= end_) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump < max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  “ (gap_limit = ((min_jump * (min_jump - 1 ) ) + (2 * max_jump ) )) ”
  &&  “ (previous = length) ”
  &&  “ (max_jump <= end_) ”
  &&  “ (end_ < 9302) ”
  &&  “ (end_ = (((CompactCoordinate ((RiverEvents (locations) (length))) (gap_limit) ((stone_count + 1 ))) + max_jump ) - 1 )) ”
  &&  “ (((end_ - max_jump ) + 1 ) <= position) ”
  &&  “ (position <= (end_ + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 101) ”
  &&  “ (WindowMinimum table ((end_ - max_jump ) + 1 ) position answer ) ”
  &&  “ (LandingTable (CompactStones (locations) (length) (gap_limit)) table min_jump max_jump ) ”
  &&  (((cost + (position * sizeof(INT)))) # Int  |-> (Znth (position - 0 ) table 0))
  **  (IntArray.missing_i cost position 0 (end_ + 1 ) table )
  **  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost (end_ + 1 ) 9302 )
.

Module Type VC_Correct.


Axiom proof_of_min_stone_landings_safety_wit_1 : min_stone_landings_safety_wit_1.
Axiom proof_of_min_stone_landings_safety_wit_2 : min_stone_landings_safety_wit_2.
Axiom proof_of_min_stone_landings_safety_wit_3 : min_stone_landings_safety_wit_3.
Axiom proof_of_min_stone_landings_safety_wit_4 : min_stone_landings_safety_wit_4.
Axiom proof_of_min_stone_landings_safety_wit_5 : min_stone_landings_safety_wit_5.
Axiom proof_of_min_stone_landings_safety_wit_6 : min_stone_landings_safety_wit_6.
Axiom proof_of_min_stone_landings_safety_wit_7 : min_stone_landings_safety_wit_7.
Axiom proof_of_min_stone_landings_safety_wit_8 : min_stone_landings_safety_wit_8.
Axiom proof_of_min_stone_landings_safety_wit_9 : min_stone_landings_safety_wit_9.
Axiom proof_of_min_stone_landings_safety_wit_10 : min_stone_landings_safety_wit_10.
Axiom proof_of_min_stone_landings_safety_wit_11 : min_stone_landings_safety_wit_11.
Axiom proof_of_min_stone_landings_safety_wit_12 : min_stone_landings_safety_wit_12.
Axiom proof_of_min_stone_landings_safety_wit_13 : min_stone_landings_safety_wit_13.
Axiom proof_of_min_stone_landings_safety_wit_14 : min_stone_landings_safety_wit_14.
Axiom proof_of_min_stone_landings_safety_wit_15 : min_stone_landings_safety_wit_15.
Axiom proof_of_min_stone_landings_safety_wit_16 : min_stone_landings_safety_wit_16.
Axiom proof_of_min_stone_landings_safety_wit_17 : min_stone_landings_safety_wit_17.
Axiom proof_of_min_stone_landings_safety_wit_18 : min_stone_landings_safety_wit_18.
Axiom proof_of_min_stone_landings_safety_wit_19 : min_stone_landings_safety_wit_19.
Axiom proof_of_min_stone_landings_safety_wit_20 : min_stone_landings_safety_wit_20.
Axiom proof_of_min_stone_landings_safety_wit_21 : min_stone_landings_safety_wit_21.
Axiom proof_of_min_stone_landings_safety_wit_22 : min_stone_landings_safety_wit_22.
Axiom proof_of_min_stone_landings_safety_wit_23 : min_stone_landings_safety_wit_23.
Axiom proof_of_min_stone_landings_safety_wit_24 : min_stone_landings_safety_wit_24.
Axiom proof_of_min_stone_landings_safety_wit_25 : min_stone_landings_safety_wit_25.
Axiom proof_of_min_stone_landings_safety_wit_26 : min_stone_landings_safety_wit_26.
Axiom proof_of_min_stone_landings_safety_wit_27 : min_stone_landings_safety_wit_27.
Axiom proof_of_min_stone_landings_safety_wit_28 : min_stone_landings_safety_wit_28.
Axiom proof_of_min_stone_landings_safety_wit_29 : min_stone_landings_safety_wit_29.
Axiom proof_of_min_stone_landings_safety_wit_30 : min_stone_landings_safety_wit_30.
Axiom proof_of_min_stone_landings_safety_wit_31 : min_stone_landings_safety_wit_31.
Axiom proof_of_min_stone_landings_safety_wit_32 : min_stone_landings_safety_wit_32.
Axiom proof_of_min_stone_landings_safety_wit_33 : min_stone_landings_safety_wit_33.
Axiom proof_of_min_stone_landings_safety_wit_34 : min_stone_landings_safety_wit_34.
Axiom proof_of_min_stone_landings_safety_wit_35 : min_stone_landings_safety_wit_35.
Axiom proof_of_min_stone_landings_safety_wit_36 : min_stone_landings_safety_wit_36.
Axiom proof_of_min_stone_landings_safety_wit_37 : min_stone_landings_safety_wit_37.
Axiom proof_of_min_stone_landings_safety_wit_38 : min_stone_landings_safety_wit_38.
Axiom proof_of_min_stone_landings_safety_wit_39 : min_stone_landings_safety_wit_39.
Axiom proof_of_min_stone_landings_safety_wit_40 : min_stone_landings_safety_wit_40.
Axiom proof_of_min_stone_landings_safety_wit_41 : min_stone_landings_safety_wit_41.
Axiom proof_of_min_stone_landings_safety_wit_42 : min_stone_landings_safety_wit_42.
Axiom proof_of_min_stone_landings_safety_wit_43 : min_stone_landings_safety_wit_43.
Axiom proof_of_min_stone_landings_safety_wit_44 : min_stone_landings_safety_wit_44.
Axiom proof_of_min_stone_landings_safety_wit_45 : min_stone_landings_safety_wit_45.
Axiom proof_of_min_stone_landings_safety_wit_46 : min_stone_landings_safety_wit_46.
Axiom proof_of_min_stone_landings_safety_wit_47 : min_stone_landings_safety_wit_47.
Axiom proof_of_min_stone_landings_safety_wit_48 : min_stone_landings_safety_wit_48.
Axiom proof_of_min_stone_landings_safety_wit_49 : min_stone_landings_safety_wit_49.
Axiom proof_of_min_stone_landings_safety_wit_50 : min_stone_landings_safety_wit_50.
Axiom proof_of_min_stone_landings_safety_wit_51 : min_stone_landings_safety_wit_51.
Axiom proof_of_min_stone_landings_safety_wit_52 : min_stone_landings_safety_wit_52.
Axiom proof_of_min_stone_landings_safety_wit_53 : min_stone_landings_safety_wit_53.
Axiom proof_of_min_stone_landings_safety_wit_54 : min_stone_landings_safety_wit_54.
Axiom proof_of_min_stone_landings_safety_wit_55 : min_stone_landings_safety_wit_55.
Axiom proof_of_min_stone_landings_safety_wit_56 : min_stone_landings_safety_wit_56.
Axiom proof_of_min_stone_landings_safety_wit_57 : min_stone_landings_safety_wit_57.
Axiom proof_of_min_stone_landings_safety_wit_58 : min_stone_landings_safety_wit_58.
Axiom proof_of_min_stone_landings_safety_wit_59 : min_stone_landings_safety_wit_59.
Axiom proof_of_min_stone_landings_safety_wit_60 : min_stone_landings_safety_wit_60.
Axiom proof_of_min_stone_landings_safety_wit_61 : min_stone_landings_safety_wit_61.
Axiom proof_of_min_stone_landings_safety_wit_62 : min_stone_landings_safety_wit_62.
Axiom proof_of_min_stone_landings_safety_wit_63 : min_stone_landings_safety_wit_63.
Axiom proof_of_min_stone_landings_safety_wit_64 : min_stone_landings_safety_wit_64.
Axiom proof_of_min_stone_landings_safety_wit_65 : min_stone_landings_safety_wit_65.
Axiom proof_of_min_stone_landings_safety_wit_66 : min_stone_landings_safety_wit_66.
Axiom proof_of_min_stone_landings_safety_wit_67 : min_stone_landings_safety_wit_67.
Axiom proof_of_min_stone_landings_safety_wit_68 : min_stone_landings_safety_wit_68.
Axiom proof_of_min_stone_landings_safety_wit_69 : min_stone_landings_safety_wit_69.
Axiom proof_of_min_stone_landings_safety_wit_70 : min_stone_landings_safety_wit_70.
Axiom proof_of_min_stone_landings_safety_wit_71 : min_stone_landings_safety_wit_71.
Axiom proof_of_min_stone_landings_safety_wit_72 : min_stone_landings_safety_wit_72.
Axiom proof_of_min_stone_landings_safety_wit_73 : min_stone_landings_safety_wit_73.
Axiom proof_of_min_stone_landings_safety_wit_74 : min_stone_landings_safety_wit_74.
Axiom proof_of_min_stone_landings_safety_wit_75 : min_stone_landings_safety_wit_75.
Axiom proof_of_min_stone_landings_safety_wit_76 : min_stone_landings_safety_wit_76.
Axiom proof_of_min_stone_landings_safety_wit_77 : min_stone_landings_safety_wit_77.
Axiom proof_of_min_stone_landings_safety_wit_78 : min_stone_landings_safety_wit_78.
Axiom proof_of_min_stone_landings_safety_wit_79 : min_stone_landings_safety_wit_79.
Axiom proof_of_min_stone_landings_safety_wit_80 : min_stone_landings_safety_wit_80.
Axiom proof_of_min_stone_landings_safety_wit_81 : min_stone_landings_safety_wit_81.
Axiom proof_of_min_stone_landings_safety_wit_82 : min_stone_landings_safety_wit_82.
Axiom proof_of_min_stone_landings_safety_wit_83 : min_stone_landings_safety_wit_83.
Axiom proof_of_min_stone_landings_safety_wit_84 : min_stone_landings_safety_wit_84.
Axiom proof_of_min_stone_landings_safety_wit_85 : min_stone_landings_safety_wit_85.
Axiom proof_of_min_stone_landings_safety_wit_86 : min_stone_landings_safety_wit_86.
Axiom proof_of_min_stone_landings_safety_wit_87 : min_stone_landings_safety_wit_87.
Axiom proof_of_min_stone_landings_safety_wit_88 : min_stone_landings_safety_wit_88.
Axiom proof_of_min_stone_landings_safety_wit_89 : min_stone_landings_safety_wit_89.
Axiom proof_of_min_stone_landings_safety_wit_90 : min_stone_landings_safety_wit_90.
Axiom proof_of_min_stone_landings_safety_wit_91 : min_stone_landings_safety_wit_91.
Axiom proof_of_min_stone_landings_safety_wit_92 : min_stone_landings_safety_wit_92.
Axiom proof_of_min_stone_landings_safety_wit_93 : min_stone_landings_safety_wit_93.
Axiom proof_of_min_stone_landings_safety_wit_94 : min_stone_landings_safety_wit_94.
Axiom proof_of_min_stone_landings_safety_wit_95 : min_stone_landings_safety_wit_95.
Axiom proof_of_min_stone_landings_safety_wit_96 : min_stone_landings_safety_wit_96.
Axiom proof_of_min_stone_landings_safety_wit_97 : min_stone_landings_safety_wit_97.
Axiom proof_of_min_stone_landings_entail_wit_1 : min_stone_landings_entail_wit_1.
Axiom proof_of_min_stone_landings_entail_wit_2_1 : min_stone_landings_entail_wit_2_1.
Axiom proof_of_min_stone_landings_entail_wit_2_2 : min_stone_landings_entail_wit_2_2.
Axiom proof_of_min_stone_landings_entail_wit_3 : min_stone_landings_entail_wit_3.
Axiom proof_of_min_stone_landings_entail_wit_4_1 : min_stone_landings_entail_wit_4_1.
Axiom proof_of_min_stone_landings_entail_wit_4_2 : min_stone_landings_entail_wit_4_2.
Axiom proof_of_min_stone_landings_entail_wit_4_3 : min_stone_landings_entail_wit_4_3.
Axiom proof_of_min_stone_landings_entail_wit_4_4 : min_stone_landings_entail_wit_4_4.
Axiom proof_of_min_stone_landings_entail_wit_5_1 : min_stone_landings_entail_wit_5_1.
Axiom proof_of_min_stone_landings_entail_wit_5_2 : min_stone_landings_entail_wit_5_2.
Axiom proof_of_min_stone_landings_entail_wit_6_1 : min_stone_landings_entail_wit_6_1.
Axiom proof_of_min_stone_landings_entail_wit_6_2 : min_stone_landings_entail_wit_6_2.
Axiom proof_of_min_stone_landings_entail_wit_6_3 : min_stone_landings_entail_wit_6_3.
Axiom proof_of_min_stone_landings_entail_wit_6_4 : min_stone_landings_entail_wit_6_4.
Axiom proof_of_min_stone_landings_entail_wit_7_1 : min_stone_landings_entail_wit_7_1.
Axiom proof_of_min_stone_landings_entail_wit_7_2 : min_stone_landings_entail_wit_7_2.
Axiom proof_of_min_stone_landings_entail_wit_7_3 : min_stone_landings_entail_wit_7_3.
Axiom proof_of_min_stone_landings_entail_wit_7_4 : min_stone_landings_entail_wit_7_4.
Axiom proof_of_min_stone_landings_entail_wit_7_5 : min_stone_landings_entail_wit_7_5.
Axiom proof_of_min_stone_landings_entail_wit_7_6 : min_stone_landings_entail_wit_7_6.
Axiom proof_of_min_stone_landings_entail_wit_7_7 : min_stone_landings_entail_wit_7_7.
Axiom proof_of_min_stone_landings_entail_wit_7_8 : min_stone_landings_entail_wit_7_8.
Axiom proof_of_min_stone_landings_entail_wit_8_1 : min_stone_landings_entail_wit_8_1.
Axiom proof_of_min_stone_landings_entail_wit_8_2 : min_stone_landings_entail_wit_8_2.
Axiom proof_of_min_stone_landings_entail_wit_9 : min_stone_landings_entail_wit_9.
Axiom proof_of_min_stone_landings_entail_wit_10_1 : min_stone_landings_entail_wit_10_1.
Axiom proof_of_min_stone_landings_entail_wit_10_2 : min_stone_landings_entail_wit_10_2.
Axiom proof_of_min_stone_landings_return_wit_1 : min_stone_landings_return_wit_1.
Axiom proof_of_min_stone_landings_return_wit_2 : min_stone_landings_return_wit_2.
Axiom proof_of_min_stone_landings_partial_solve_wit_1 : min_stone_landings_partial_solve_wit_1.
Axiom proof_of_min_stone_landings_partial_solve_wit_2 : min_stone_landings_partial_solve_wit_2.
Axiom proof_of_min_stone_landings_partial_solve_wit_3 : min_stone_landings_partial_solve_wit_3.
Axiom proof_of_min_stone_landings_partial_solve_wit_4 : min_stone_landings_partial_solve_wit_4.
Axiom proof_of_min_stone_landings_partial_solve_wit_5 : min_stone_landings_partial_solve_wit_5.
Axiom proof_of_min_stone_landings_partial_solve_wit_6 : min_stone_landings_partial_solve_wit_6.
Axiom proof_of_min_stone_landings_partial_solve_wit_7 : min_stone_landings_partial_solve_wit_7.
Axiom proof_of_min_stone_landings_partial_solve_wit_8 : min_stone_landings_partial_solve_wit_8.
Axiom proof_of_min_stone_landings_partial_solve_wit_9 : min_stone_landings_partial_solve_wit_9.
Axiom proof_of_min_stone_landings_partial_solve_wit_10 : min_stone_landings_partial_solve_wit_10.
Axiom proof_of_min_stone_landings_partial_solve_wit_11 : min_stone_landings_partial_solve_wit_11.
Axiom proof_of_min_stone_landings_partial_solve_wit_12 : min_stone_landings_partial_solve_wit_12.
Axiom proof_of_min_stone_landings_partial_solve_wit_13 : min_stone_landings_partial_solve_wit_13.
Axiom proof_of_min_stone_landings_partial_solve_wit_14 : min_stone_landings_partial_solve_wit_14.
Axiom proof_of_min_stone_landings_partial_solve_wit_15 : min_stone_landings_partial_solve_wit_15.

End VC_Correct.
