From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.klibc_qsort Require Export sort_uchars_c_program.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_uchars_lib.
Module Export ProgramPredicates := sort_uchars_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sort_uchars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * u8; u64], void)%ctype
  (fun '((_ as base), (_ as count)) =>
  (“ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray.full base count values )))
  (fun '((_ as base), (_ as count)) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (UCharArray.full base count result )))
  F.
End WithCEnv.
End sort_uchars.
Module cmp_uchar.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (a: Z),
ALL (b: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (0 <= a) ”
  &&  “ (a <= 255) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 255) ”
  &&  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (a - b )) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 255) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 255) ”
  &&  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)))
  F.
End WithCEnv.
End cmp_uchar.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.default.
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.pure_bytes.
End WithCEnv.
End qsort.
End Specs.

Module FnPtrSpec.
Module sort_uchars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_uchars" ) ) Specs.sort_uchars.default.
End WithCEnv.
End sort_uchars.
Module cmp_uchar.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_uchar" ) ) Specs.cmp_uchar.default.
End WithCEnv.
End cmp_uchar.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.default.
Definition pure_bytes : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.pure_bytes.
End WithCEnv.
End qsort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition qsort_sig : FuncSig := ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype.

Definition qsort_default : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (le_2: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le_2 ) ”
  &&  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le_2) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le_2 result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )))
  F.

Definition qsort_pure_bytes : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Prop))),
ALL (le_2: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le_2 ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le_2) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le_2 result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
  F.

End NamedFunctionSpecs.
