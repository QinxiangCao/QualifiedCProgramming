From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.klibc_qsort Require Export qsort_int_c_program.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_int_lib.
Module Export ProgramPredicates := qsort_int_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module median_of_three.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun base =>
  ((IntArray.full base 3 values )))
  (fun base retval =>
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  “ (retval = ((@Znth Z) (1) (result) (0))) ”
  &&  (IntArray.full base 3 result )))
  F.
End WithCEnv.
End median_of_three.
Module sort_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; u64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; u64], void)%ctype
  (fun '((_ as base), (_ as count)) =>
  (“ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (IntArray.full base count values )))
  (fun '((_ as base), (_ as count)) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (IntArray.full base count result )))
  F.
End WithCEnv.
End sort_ints.
Module cmp_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (a: Z),
ALL (b: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (((p) # Int  |-> a)
  **  ((q) # Int  |-> b)))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (Z.sgn ((a - b )))) ”
  &&  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)))
  F.
End WithCEnv.
End cmp_int.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition int_ascending : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (original: (@list Z)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = sizeof(INT)) ”
  &&  “ (nmemb = ((@Zlength Z) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_int" ) )) ”
  &&  (IntArray.full base nmemb original )
&&
(func_ptr_spec ( &( "cmp_int" ) ) (fun F_2 =>
ALL (a: Z),
ALL (b: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (((p) # Int  |-> a)
  **  ((q) # Int  |-> b)))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (Z.sgn ((a - b )))) ”
  &&  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)))
  F_2)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) original result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (IntArray.full base nmemb result )))
  F.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.default.
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.pure_bytes.
End WithCEnv.
End qsort.
End Specs.

Module FnPtrSpec.
Module median_of_three.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "median_of_three" ) ) Specs.median_of_three.default.
End WithCEnv.
End median_of_three.
Module sort_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_ints" ) ) Specs.sort_ints.default.
End WithCEnv.
End sort_ints.
Module cmp_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_int" ) ) Specs.cmp_int.default.
End WithCEnv.
End cmp_int.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition int_ascending : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.int_ascending.
Definition default : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.default.
Definition pure_bytes : Assertion := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.FnPtrSpec.qsort.pure_bytes.
End WithCEnv.
End qsort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition qsort_sig : FuncSig := ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype.

Definition qsort_int_ascending : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL (original: (@list Z)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = sizeof(INT)) ”
  &&  “ (nmemb = ((@Zlength Z) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_int" ) )) ”
  &&  (IntArray.full base nmemb original )
&&
(FnPtrSpec.cmp_int.default))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) original result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (IntArray.full base nmemb result )))
  F.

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
