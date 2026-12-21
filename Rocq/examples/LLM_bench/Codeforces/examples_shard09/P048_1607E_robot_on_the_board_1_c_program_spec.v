From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P048_1607E_robot_on_the_board_1_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_lib.
Module Export ProgramPredicates := P048_1607E_robot_on_the_board_1_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (moves: (@list Z)),
HoareFun ([ * i8; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as s), ((_ as n), ((_ as m), ((_ as row), (_ as col))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (1 <= ((@Zlength Z) (moves))) ”
  &&  “ (((@Zlength Z) (moves)) <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (moves)))) -> (((((Znth i moves 0) = 76) \/ ((Znth i moves 0) = 82)) \/ ((Znth i moves 0) = 68)) \/ ((Znth i moves 0) = 85))) ”
  &&  (CharArray.full s (((@Zlength Z) (moves)) + 1 ) ((@app Z) (moves) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_full row 1 )
  **  (IntArray.undef_full col 1 )))
  (fun '((_ as s), ((_ as n), ((_ as m), ((_ as row), (_ as col))))) (_ : unit) =>
  (EX (out: (Z * Z)) ,
  “ (Spec n m moves out ) ”
  &&  (CharArray.full s (((@Zlength Z) (moves)) + 1 ) ((@app Z) (moves) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full row 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full col 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
