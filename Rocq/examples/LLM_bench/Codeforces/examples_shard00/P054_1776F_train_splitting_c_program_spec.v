From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P054_1776F_train_splitting_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.
Module Export ProgramPredicates := P054_1776F_train_splitting_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (e: (@list (Z * Z))),
ALL (u_data: (@list Z)),
ALL (v_data: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as u), ((_ as v), (_ as colors))))) =>
  (“ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength (Z * Z)) (e)) <= 1225) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n)))) ”
  &&  “ (Pre n e ) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant)))))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )))
  (fun '((_ as n), ((_ as m), ((_ as u), ((_ as v), (_ as colors))))) retval =>
  (EX (color_count: Z)  (result: (@list Z)) ,
  “ (Spec n e ((@pair Z (@list Z)) (color_count) (result)) ) ”
  &&  “ (retval = color_count) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End WithCEnv.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End WithCEnv.
End calloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
