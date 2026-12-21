From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P046_1082C_multi_subject_competition_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.
Module Export ProgramPredicates := P046_1082C_multi_subject_competition_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "anonymous P046_1082C_multi_subject_competition struct 1"; i32; i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (students: (@list (Z * Z))),
ALL (raw: (@list Z)),
HoareFun ([ * struct "anonymous P046_1082C_multi_subject_competition struct 1"; i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as n), (_ as m))) =>
  (“ (1 <= ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength (Z * Z)) (students)) <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000)))) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant)))))) ”
  &&  (IntArray.full a (2 * n ) raw )))
  (fun '((_ as a), ((_ as n), (_ as m))) retval =>
  (EX (students_after: (@list (Z * Z)))  (raw_after: (@list Z)) ,
  “ (Spec m students retval ) ”
  &&  “ (Permutation students students_after ) ”
  &&  “ (((@Zlength Z) (raw_after)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_after 0) = ((@fst Z Z) ((Znth i students_after inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_after 0) = ((@snd Z Z) ((Znth i students_after inhabitant)))))) ”
  &&  (IntArray.full a (2 * n ) raw_after )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition free_int64 : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (Int64Array.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition qsort_candidates : naive_C_Rules.Spec ([ * struct "anonymous P046_1082C_multi_subject_competition struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (contents: (@list (Z * Z))),
ALL (raw_contents: (@list Z)),
HoareFun ([ * struct "anonymous P046_1082C_multi_subject_competition struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength (Z * Z)) (contents))) ”
  &&  “ (((@Zlength Z) (raw_contents)) = (2 * nmemb )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < nmemb)) -> (((Znth (2 * i ) raw_contents 0) = ((@fst Z Z) ((Znth i contents inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_contents 0) = ((@snd Z Z) ((Znth i contents inhabitant)))))) ”
  &&  (IntArray.full base (2 * nmemb ) raw_contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list (Z * Z)))  (raw_sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nmemb) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * nmemb )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < nmemb)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant)))))) ”
  &&  (IntArray.full base (2 * nmemb ) raw_sorted )))
  F.
End WithCEnv.
End qsort.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition calloc_int64 : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End WithCEnv.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition qsort_candidates : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_candidates.
End WithCEnv.
End qsort.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End WithCEnv.
End calloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 CEnv P046_1082C_multi_subject_competition_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
