From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P011_765A_neverending_competitions_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_lib.
Module Export ProgramPredicates := P011_765A_neverending_competitions_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * (CT_array (i8) (Some 16)); i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited ((@list Z) * (@list Z))),
ALL (home_data: (@list Z)),
ALL (flights_data: (@list ((@list Z) * (@list Z)))),
ALL (flight_rows: (@list (@list (@option Z)))),
HoareFun ([ * i8;  * (CT_array (i8) (Some 16)); i32], i32)%ctype
  (fun '((_ as home), ((_ as flights), (_ as n))) =>
  (“ (((@Zlength Z) (home_data)) = 3) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90))) ”
  &&  “ (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data))) ”
  &&  “ (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100) ”
  &&  “ (Pre home_data flights_data ) ”
  &&  “ (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data))) ”
  &&  “ (((@Zlength (@list (@option Z))) (flight_rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )))
  (fun '((_ as home), ((_ as flights), (_ as n))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (Spec home_data flights_data result ) ”
  &&  “ (retval = 1) ”
  &&  “ (result = ((@cons Z) (104) (((@cons Z) (111) (((@cons Z) (109) (((@cons Z) (101) ((@nil Z)))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows ))
  (EX (result_2: (@list Z)) ,
  “ (Spec home_data flights_data result_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (result_2 = ((@cons Z) (99) (((@cons Z) (111) (((@cons Z) (110) (((@cons Z) (116) (((@cons Z) (101) (((@cons Z) (115) (((@cons Z) (116) ((@nil Z)))))))))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows ))))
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
