From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.
Module Export ProgramPredicates := P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
HoareFun ([i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as eu), (_ as ev))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )))
  (fun '((_ as n), ((_ as eu), (_ as ev))) retval =>
(orp
  (EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z)))))  (edges: (@list (Z * Z)))  (us: (@list Z))  (vs: (@list Z)) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = ((@Some (@list (Z * Z))) (edges))) ”
  &&  “ (retval = 1) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (us)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (vs)) = (n - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n - 1 ))) -> (((Znth i us 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i vs 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu (n - 1 ) us )
  **  (IntArray.full ev (n - 1 ) vs ))
  (EX (out_2: ((@option (@list (Z * Z))) * (@option (@list (Z * Z))))) ,
  “ (Spec n out_2 ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out_2)) = (@None (@list (Z * Z)))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))))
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
