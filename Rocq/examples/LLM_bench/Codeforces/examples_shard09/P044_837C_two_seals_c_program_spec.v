From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P044_837C_two_seals_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib.
Module Export ProgramPredicates := P044_837C_two_seals_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (paper: (Z * Z)),
ALL (seals: (@list (Z * Z))),
HoareFun ([ * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as a), (_ as b))))) =>
  (EX (xs_spec: (@list Z))  (ys_spec: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100))) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant)))))) ”
  &&  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )))
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as a), (_ as b))))) retval =>
  (EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (Spec paper seals retval ) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec_2 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec_2 0) = ((@snd Z Z) ((Znth i seals inhabitant)))))) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )))
  F.
End WithCEnv.
End solver.
Module fits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as w1), ((_ as h1), ((_ as w2), ((_ as h2), ((_ as a), (_ as b)))))) =>
  (“ (1 <= w1) ”
  &&  “ (w1 <= 100) ”
  &&  “ (1 <= h1) ”
  &&  “ (h1 <= 100) ”
  &&  “ (1 <= w2) ”
  &&  “ (w2 <= 100) ”
  &&  “ (1 <= h2) ”
  &&  “ (h2 <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  emp))
  (fun '((_ as w1), ((_ as h1), ((_ as w2), ((_ as h2), ((_ as a), (_ as b)))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp)))
  F.
End WithCEnv.
End fits.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module fits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "fits" ) ) Specs.fits.default.
End WithCEnv.
End fits.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
