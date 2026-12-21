From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P041_1054C_candies_distribution_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P041_1054C_candies_distribution_lib.
Module Export ProgramPredicates := P041_1054C_candies_distribution_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l_data: (@list Z)),
ALL (r_data: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as a)))) =>
  (“ (1 <= ((@Zlength Z) (l_data))) ”
  &&  “ (((@Zlength Z) (l_data)) <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data))))) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.undef_full a n )))
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as a)))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec l_data r_data ((@Some (@list Z)) (result)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n result ))
  (EX (post: (@list Z)) ,
  “ (retval = 0) ”
  &&  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n post ))))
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
