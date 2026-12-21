From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P028_474B_worms_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.
Module Export ProgramPredicates := P028_474B_worms_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64; i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (pile_sizes: (@list Z)),
ALL (worm_queries: (@list Z)),
HoareFun ([ * i32; i32;  * i64; i32;  * i32;  * i64], void)%ctype
  (fun '((_ as piles), ((_ as n), ((_ as queries), ((_ as m), ((_ as out), (_ as pre)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i pile_sizes 0)) /\ ((Znth i pile_sizes 0) <= 1000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (1 <= (Znth i worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full_shape pre (n + 1 ) )))
  (fun '((_ as piles), ((_ as n), ((_ as queries), ((_ as m), ((_ as out), (_ as pre)))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec pile_sizes worm_queries result ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full out m result )
  **  (Int64Array.full_shape pre (n + 1 ) )))
  F.
End WithCEnv.
End solver.
Module locate_pile.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i32)%ctype :=
  fun F =>
ALL (pile_sizes: (@list Z)),
ALL (prefix: (@list Z)),
HoareFun ([ * i64; i32; i64], i32)%ctype
  (fun '((_ as pre), ((_ as n), (_ as q))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )))
  (fun '((_ as pre), ((_ as n), (_ as q))) retval =>
  (“ (PileIndex pile_sizes q retval ) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )))
  F.
End WithCEnv.
End locate_pile.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module locate_pile.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "locate_pile" ) ) Specs.locate_pile.default.
End WithCEnv.
End locate_pile.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
