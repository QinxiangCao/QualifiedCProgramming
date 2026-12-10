From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i32)%ctype
  (fun '((_ as t), ((_ as s), (_ as q))) =>
  (“ (2 <= q) ”
  &&  “ (q <= 10000) ”
  &&  “ (1 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= 100000) ”
  &&  emp))
  (fun '((_ as t), ((_ as s), (_ as q))) retval =>
  (“ (Spec t s q retval ) ”
  &&  emp))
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
forall (t: Z) (s: Z) (q: Z)  (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)),
  ((( &( "starts" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "q" ) )) # Int64  |-> q)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "s" ) )) # Int64  |-> s_2)
  **  ((( &( "starts" ) )) # Int  |-> starts)
|--
  “ ((s_2 * q ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s_2 * q )) ”
.

Definition solver_safety_wit_3 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "s" ) )) # Int64  |-> (s_2 * q ))
  **  ((( &( "starts" ) )) # Int  |-> starts)
|--
  “ ((starts + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (starts + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "s" ) )) # Int64  |-> (s_2 * q ))
  **  ((( &( "starts" ) )) # Int  |-> starts)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (t: Z) (s: Z) (q: Z)  (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)),
  TT && emp 
|--
  “ (2 <= q) ”
  &&  “ (q <= 10000) ”
  &&  “ (1 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= ((t - 1 ) * q )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < s) ”
  &&  “ (MusicLoopInvariant t s q 0 s ) ”
  &&  emp
) \/
(
forall (t: Z) (s: Z) (q: Z)  (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)),
  TT && emp 
|--
  “ (MusicLoopInvariant t s q 0 s ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (t: Z) (s: Z) (q: Z)  (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)),
  (MusicLoopInvariant t s q 0 s )
.

Definition solver_entail_wit_2 :=
(
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  TT && emp 
|--
  “ (2 <= q) ”
  &&  “ (q <= 10000) ”
  &&  “ (1 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= 100000) ”
  &&  “ (1 <= (s_2 * q )) ”
  &&  “ ((s_2 * q ) <= ((t - 1 ) * q )) ”
  &&  “ (0 <= (starts + 1 )) ”
  &&  “ ((starts + 1 ) < (s_2 * q )) ”
  &&  “ (MusicLoopInvariant t s q (starts + 1 ) (s_2 * q ) ) ”
  &&  emp
) \/
(
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  TT && emp 
|--
  “ (MusicLoopInvariant t s q (starts + 1 ) (s_2 * q ) ) ”
  &&  “ ((s_2 * q ) <= ((t - 1 ) * q )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  (MusicLoopInvariant t s q (starts + 1 ) (s_2 * q ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  ((s_2 * q ) <= ((t - 1 ) * q ))
.

Definition solver_return_wit_1 :=
(
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  TT && emp 
|--
  “ (Spec t s q starts ) ”
  &&  emp
) \/
(
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  TT && emp 
|--
  “ (Spec t s q starts ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (t: Z) (s: Z) (q: Z) (s_2: Z) (starts: Z)  (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1 ) * q ))) (PreH9 : (0 <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2 )),
  (Spec t s q starts )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.

End VC_Correct.
