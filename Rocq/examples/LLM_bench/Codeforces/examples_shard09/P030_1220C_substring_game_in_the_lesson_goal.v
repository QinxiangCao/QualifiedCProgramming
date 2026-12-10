From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i8], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i8], void)%ctype
  (fun '((_ as s), ((_ as n), (_ as win))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.undef_full win n )))
  (fun '((_ as s), ((_ as n), (_ as win))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec text out ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win n out )))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "mn" ) )) # Char  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full win n )
|--
  “ ((122 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (122 + 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "mn" ) )) # Char  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full win n )
|--
  “ (122 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 122) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "mn" ) )) # Char  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full win n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "mn" ) )) # Char  |-> (122 + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full win n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> mn)
|--
  “ False ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> (Znth k text 0))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> (Znth k text 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> mn)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> mn)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> mn)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "win" ) )) # Ptr  |-> win)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "mn" ) )) # Char  |-> mn)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (CharArray.full s n text )
  **  (CharArray.undef_full win n )
|--
  EX (out: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (PrefixMinimum text 0 (122 + 1 ) ) ”
  &&  “ (SpecPrefix text 0 out ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win 0 out )
  **  (CharArray.undef_seg win 0 n )
) \/
(
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  TT && emp 
|--
  “ (SpecPrefix text 0 (@nil Z) ) ”
  &&  “ (PrefixMinimum text 0 (122 + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (SpecPrefix text 0 (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (PrefixMinimum text 0 (122 + 1 ) )
.

Definition solver_entail_wit_2_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (PrefixMinimum text (k + 1 ) (Znth k text 0) ) ”
  &&  “ (SpecPrefix text (k + 1 ) out_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) out_2 )
  **  (CharArray.undef_seg win (k + 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  TT && emp 
|--
  “ (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (PrefixMinimum text (k + 1 ) (Znth k text 0) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (PrefixMinimum text (k + 1 ) (Znth k text 0) )
.

Definition solver_entail_wit_2_2 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (PrefixMinimum text (k + 1 ) mn ) ”
  &&  “ (SpecPrefix text (k + 1 ) out_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) out_2 )
  **  (CharArray.undef_seg win (k + 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  TT && emp 
|--
  “ (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ (PrefixMinimum text (k + 1 ) mn ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (PrefixMinimum text (k + 1 ) mn )
.

Definition solver_entail_wit_2_3 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (PrefixMinimum text (k + 1 ) mn ) ”
  &&  “ (SpecPrefix text (k + 1 ) out_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) out_2 )
  **  (CharArray.undef_seg win (k + 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  TT && emp 
|--
  “ (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  “ (PrefixMinimum text (k + 1 ) mn ) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (SpecPrefix text (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) >= mn)) (PreH2 : (mn < (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (PrefixMinimum text (k + 1 ) mn )
.

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn )) (PreH9 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win k out )
  **  (CharArray.undef_seg win k n )
|--
  EX (out_2: (@list Z)) ,
  “ (Spec text out_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win n out_2 )
) \/
(
forall (text: (@list Z)) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn )) (PreH9 : (SpecPrefix text k out )),
  (CharArray.full win k out )
|--
  EX (out_2: (@list Z)) ,
  “ (Spec text out_2 ) ”
  &&  (CharArray.full win n out_2 )
).

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn )) (PreH9 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win k out )
  **  (CharArray.undef_seg win k n )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char  |-> (Znth k text 0))
  **  (CharArray.missing_i s k 0 n text )
  **  (CharArray.full win k out )
  **  (CharArray.undef_seg win k n )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (mn >= (Znth k text 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn )) (PreH10 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win k out )
  **  (CharArray.undef_seg win k n )
|--
  “ (mn >= (Znth k text 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((win + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  (CharArray.full s n text )
  **  (CharArray.full win k out )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (mn < (Znth k text 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn )) (PreH10 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win k out )
  **  (CharArray.undef_seg win k n )
|--
  “ (mn < (Znth k text 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((win + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  (CharArray.full s n text )
  **  (CharArray.full win k out )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (mn >= (Znth k text 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn )) (PreH10 : (SpecPrefix text k out )),
  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  (CharArray.full s n text )
|--
  “ (mn >= (Znth k text 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char  |-> (Znth k text 0))
  **  (CharArray.missing_i s k 0 n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : (mn < (Znth k text 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn )) (PreH10 : (SpecPrefix text k out )),
  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
  **  (CharArray.full s n text )
|--
  “ (mn < (Znth k text 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char  |-> (Znth k text 0))
  **  (CharArray.missing_i s k 0 n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (1) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (win: Z) (out: (@list Z)) (k: Z) (mn: Z)  (PreH1 : ((Znth k text 0) < mn)) (PreH2 : (mn >= (Znth k text 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn )) (PreH11 : (SpecPrefix text k out )),
  (CharArray.full s n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
|--
  “ ((Znth k text 0) < mn) ”
  &&  “ (mn >= (Znth k text 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (PrefixMinimum text k mn ) ”
  &&  “ (SpecPrefix text k out ) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char  |-> (Znth k text 0))
  **  (CharArray.missing_i s k 0 n text )
  **  (CharArray.full win (k + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg win (k + 1 ) n )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.

End VC_Correct.
