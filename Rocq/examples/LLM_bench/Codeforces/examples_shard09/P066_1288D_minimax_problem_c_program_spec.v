From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P066_1288D_minimax_problem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_lib.
Module Export ProgramPredicates := P066_1288D_minimax_problem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as rep), ((_ as bi), (_ as bj)))))) =>
  (“ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as rep), ((_ as bi), (_ as bj)))))) (_ : unit) =>
  (EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )))
  F.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
ALL (old_bi: (@list (@option Z))),
ALL (old_bj: (@list (@option Z))),
HoareFun ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as x), ((_ as rep), ((_ as bi), (_ as bj))))))) =>
  (“ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as x), ((_ as rep), ((_ as bi), (_ as bj))))))) retval =>
(orp
  (EX (reps: (@list Z))  (i: Z)  (j: Z) ,
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 1) ”
  &&  “ (PairAtLeast rows x i j ) ”
  &&  (IntArray.full bi 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps ))
  (EX (reps_2: (@list Z)) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (retval = 0) ”
  &&  “ ~((FeasibleAtThreshold rows x )) ”
  &&  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 ))))
  F.
End WithCEnv.
End feasible.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End WithCEnv.
End feasible.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
