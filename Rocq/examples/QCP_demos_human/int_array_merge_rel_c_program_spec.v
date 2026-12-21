From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export int_array_merge_rel_c_program.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.int_array_merge_rel_lib.
Module Export ProgramPredicates := int_array_merge_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mergeSort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (l0: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l0))) (c)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) l0 )
  **  (IntArray.seg ret l (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l1)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) l2 )
  **  (IntArray.seg ret l (r + 1 ) l1 )))
  F.
End WithCEnv.
End mergeSort.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (s2: (@list Z)),
ALL (l0: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as p), ((_ as q), ((_ as r), (_ as ret))))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= q) ”
  &&  “ (q < r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr p (q + 1 ) s1 )
  **  (IntArray.seg arr (q + 1 ) (r + 1 ) s2 )
  **  (IntArray.seg ret p (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as p), ((_ as q), ((_ as r), (_ as ret))))) (_ : unit) =>
  (EX (s3: (@list Z))  (l1: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (IntArray.seg arr p (r + 1 ) l1 )
  **  (IntArray.seg ret p (r + 1 ) s3 )))
  F.
End WithCEnv.
End merge.
End Specs.

Module FnPtrSpec.
Module mergeSort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mergeSort" ) ) Specs.mergeSort.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "mergeSort" ) ) Specs.mergeSort.low_level_spec_aux.
End WithCEnv.
End mergeSort.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End WithCEnv.
End merge.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition mergeSort_sig : FuncSig := ([ * i32; i32; i32;  * i32], void)%ctype.

Definition mergeSort_low_level_spec : naive_C_Rules.Spec mergeSort_sig :=
  fun F =>
ALL (s1: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (s1)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) s1 )
  **  (IntArray.seg ret l (r + 1 ) s1 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (s2: (@list Z))  (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s2)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) s3 )
  **  (IntArray.seg ret l (r + 1 ) s2 )))
  F.

Definition mergeSort_low_level_spec_aux : naive_C_Rules.Spec mergeSort_sig :=
  fun F =>
ALL B : Type,
ALL (l0: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l0))) (c)) X ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ ((r + 1 ) <= INT_MAX) ”
  &&  (IntArray.seg arr l (r + 1 ) l0 )
  **  (IntArray.seg ret l (r + 1 ) l0 )))
  (fun '((_ as arr), ((_ as l), ((_ as r), (_ as ret)))) (_ : unit) =>
  (EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l1)) X ) ”
  &&  (IntArray.seg arr l (r + 1 ) l2 )
  **  (IntArray.seg ret l (r + 1 ) l1 )))
  F.

End NamedFunctionSpecs.
