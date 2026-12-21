From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.klibc_qsort Require Export sort_jobs_c_program.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_jobs_lib.
Module Export ProgramPredicates := sort_jobs_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module cmp_job_priority.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutJob : @RecordLayoutJob CEnv sort_jobs_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (a: RecordJob),
ALL (b: RecordJob),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((StructPredJob p a )
  **  (StructPredJob q b )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )))
  F.
End WithCEnv.
End cmp_job_priority.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutJob : @RecordLayoutJob CEnv sort_jobs_c_program.ProgramArch.pointer_model}.
Definition job_priority_descending : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (original: (@list RecordJob)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = 8) ”
  &&  “ (nmemb = ((@Zlength RecordJob) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_job_priority" ) )) ”
  &&  “ (job_layout ) ”
  &&  (StructJobArray.full base nmemb original )
&&
(func_ptr_spec ( &( "cmp_job_priority" ) ) (fun F_2 =>
ALL (a: RecordJob),
ALL (b: RecordJob),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((StructPredJob p a )
  **  (StructPredJob q b )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )))
  F_2)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list RecordJob)) ,
  “ ((@Permutation RecordJob) original result ) ”
  &&  “ ((@Sorted RecordJob) job_le result ) ”
  &&  (StructJobArray.full base nmemb result )))
  F.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.default.
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.pure_bytes.
End WithCEnv.
End qsort.
End Specs.

Module FnPtrSpec.
Module cmp_job_priority.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutJob : @RecordLayoutJob CEnv sort_jobs_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_job_priority" ) ) Specs.cmp_job_priority.default.
End WithCEnv.
End cmp_job_priority.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutJob : @RecordLayoutJob CEnv sort_jobs_c_program.ProgramArch.pointer_model}.
Definition job_priority_descending : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.job_priority_descending.
Definition default : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.default.
Definition pure_bytes : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.pure_bytes.
End WithCEnv.
End qsort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutJob : @RecordLayoutJob CEnv sort_jobs_c_program.ProgramArch.pointer_model}.
Definition qsort_sig : FuncSig := ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype.

Definition qsort_job_priority_descending : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL (original: (@list RecordJob)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = 8) ”
  &&  “ (nmemb = ((@Zlength RecordJob) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_job_priority" ) )) ”
  &&  “ (job_layout ) ”
  &&  (StructJobArray.full base nmemb original )
&&
(FnPtrSpec.cmp_job_priority.default))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list RecordJob)) ,
  “ ((@Permutation RecordJob) original result ) ”
  &&  “ ((@Sorted RecordJob) job_le result ) ”
  &&  (StructJobArray.full base nmemb result )))
  F.

Definition qsort_default : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )))
  F.

Definition qsort_pure_bytes : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Prop))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
  F.

End NamedFunctionSpecs.
