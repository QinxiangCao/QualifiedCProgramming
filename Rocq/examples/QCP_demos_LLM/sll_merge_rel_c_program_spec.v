From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export sll_merge_rel_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Module Export ProgramPredicates := sll_merge_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module merge_sort3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End merge_sort3.
Module merge_sort2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End merge_sort2.
Module length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll x l )))
  F.
End WithCEnv.
End length.
Module insertion_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End insertion_sort.
Module merge_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((mergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End merge_sort.
Module split_rec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
End WithCEnv.
End split_rec.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (s1: (@list Z)),
ALL (s2: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (merge_rel (s1) (s2)) X ) ”
  &&  (sll x s1 )
  **  (sll y s2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (s3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (s3)) X ) ”
  &&  (sll retval s3 )))
  F.
End WithCEnv.
End merge.
End Specs.

Module FnPtrSpec.
Module merge_sort3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort3" ) ) Specs.merge_sort3.high_level_spec.
End WithCEnv.
End merge_sort3.
Module merge_sort2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort2" ) ) Specs.merge_sort2.high_level_spec.
End WithCEnv.
End merge_sort2.
Module length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "length" ) ) Specs.length.default.
End WithCEnv.
End length.
Module insertion_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "insertion_sort" ) ) Specs.insertion_sort.default.
End WithCEnv.
End insertion_sort.
Module merge_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "merge_sort" ) ) Specs.merge_sort.high_level_spec.
End WithCEnv.
End merge_sort.
Module split_rec.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "split_rec" ) ) Specs.split_rec.high_level_spec.
End WithCEnv.
End split_rec.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End WithCEnv.
End merge.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_merge_rel_c_program.ProgramArch.pointer_model}.
Definition merge_sort3_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort3_low_level_spec : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort3_low_level_spec_aux : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort3_high_level_spec : naive_C_Rules.Spec merge_sort3_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort2_low_level_spec : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (gmergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_low_level_spec_aux : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((gmergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort2_high_level_spec : naive_C_Rules.Spec merge_sort2_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition merge_sort_low_level_spec : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (mergesortrec (l)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (@list Z)) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_low_level_spec_aux : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (c: ((@list Z) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (@list Z) B) ((mergesortrec (l))) (c)) X ) ”
  &&  (sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Z) (@ StateRelMonad.M  unit B)) (c) (l0)) X ) ”
  &&  (sll retval l0 )))
  F.

Definition merge_sort_high_level_spec : naive_C_Rules.Spec merge_sort_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (incr l0 ) ”
  &&  (sll retval l0 )))
  F.

Definition split_rec_sig : FuncSig := ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype.

Definition split_rec_low_level_spec : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

Definition split_rec_low_level_spec_aux : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL B : Type,
ALL (l: (@list Z)),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (c: (((@list Z) * (@list Z)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) B) ((split_rec_rel (l) (l1) (l2))) (c)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf ((@list Z) * (@list Z)) (@ StateRelMonad.M  unit B)) (c) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

Definition split_rec_high_level_spec : naive_C_Rules.Spec split_rec_sig :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rel (l)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.

End NamedFunctionSpecs.
