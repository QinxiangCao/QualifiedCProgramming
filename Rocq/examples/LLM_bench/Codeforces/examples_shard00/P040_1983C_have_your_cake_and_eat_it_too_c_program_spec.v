From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P040_1983C_have_your_cake_and_eat_it_too_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_lib.
Module Export ProgramPredicates := P040_1983C_have_your_cake_and_eat_it_too_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i64; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
ALL (c: (@list Z)),
HoareFun ([ *  * i64; i32;  * i32], i32)%ctype
  (fun '((_ as v), ((_ as n), (_ as out))) =>
  (“ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 )))
  (fun '((_ as v), ((_ as n), (_ as out))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (Spec a b c (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.undef_full out 6 ))
  (EX (result: (@list Z))  (raw_result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec a b c ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full out 6 raw_result ))))
  F.
End WithCEnv.
End solver.
Module try_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i64; i32; i64;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
ALL (c: (@list Z)),
ALL (ord: (@list Z)),
HoareFun ([ *  * i64; i32; i64;  * i32;  * i32], i32)%ctype
  (fun '((_ as v), ((_ as n), ((_ as need), ((_ as order), (_ as out))))) =>
  (“ (3 <= ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (a)) <= 200000) ”
  &&  “ (((@Zlength Z) (b)) = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (c)) = ((@Zlength Z) (a))) ”
  &&  “ forall (row : Z), forall (col : Z), (((((0 <= row) /\ (row < 3)) /\ (0 <= col)) /\ (col < ((@Zlength Z) (a)))) -> ((1 <= ((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0))) /\ (((@Znth Z) (col) (((@Znth (@list Z)) (row) (((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z))))))))) ((@nil Z)))) (0)) <= 1000000))) ”
  &&  “ (Pre a b c ) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (need = (((sum (a)) + 2 ) ÷ 3 )) ”
  &&  “ (CakeOrder ord ) ”
  &&  “ (((@Zlength Z) (ord)) = 3) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 )))
  (fun '((_ as v), ((_ as n), ((_ as need), ((_ as order), (_ as out))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (TryOrderSpec a b c ord (@None (@list Z)) ) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.undef_full out 6 ))
  (EX (result: (@list Z))  (raw_result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (TryOrderSpec a b c ord ((@Some (@list Z)) (result)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 6)) -> ((Znth i raw_result 0) = ((Znth i result 0) + 1 ))) ”
  &&  (Int64PtrArray2.full v 3 ((@cons (@list Z)) (a) (((@cons (@list Z)) (b) (((@cons (@list Z)) (c) ((@nil (@list Z)))))))) )
  **  (IntArray.full order 3 ord )
  **  (IntArray.full out 6 raw_result ))))
  F.
End WithCEnv.
End try_order.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module try_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "try_order" ) ) Specs.try_order.default.
End WithCEnv.
End try_order.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
