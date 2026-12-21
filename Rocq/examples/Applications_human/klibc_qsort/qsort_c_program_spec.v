From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.klibc_qsort Require Export qsort_c_program.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Module Export ProgramPredicates := qsort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module qsort_swap_elements.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (a: A),
ALL (b: A),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as p), ((_ as q), (_ as size))) =>
  (((@qsort_element_at A) repr p size a )
  **  ((@qsort_element_at A) repr q size b )))
  (fun '((_ as p), ((_ as q), (_ as size))) (_ : unit) =>
  (((@qsort_element_at A) repr p size b )
  **  ((@qsort_element_at A) repr q size a )))
  F.
End WithCEnv.
End qsort_swap_elements.
Module qsort_close_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64; u64; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (values: (@list A)),
ALL (rows: (@list (@list Z))),
ALL (a: A),
ALL (b: A),
HoareFun ([ * u8; u64; u64; u64], void)%ctype
  (fun '((_ as base), ((_ as size), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < ((@Zlength A) (values))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values))) ”
  &&  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )))
  (fun '((_ as base), ((_ as size), ((_ as i), (_ as j)))) (_ : unit) =>
  (EX (sorted_rows: (@list (@list Z))) ,
  (UCharArray2.full base ((@Zlength A) (values)) size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) (j) (a) (b)) sorted_rows )))
  F.
End WithCEnv.
End qsort_close_pair.
Module qsort_open_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64; u64; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (values: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * u8; u64; u64; u64], void)%ctype
  (fun '((_ as base), ((_ as size), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < ((@Zlength A) (values))) ”
  &&  (UCharArray2.full base ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs A) repr values rows )))
  (fun '((_ as base), ((_ as size), ((_ as i), (_ as j)))) (_ : unit) =>
  (EX (a: A)  (b: A) ,
  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values j b ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values))) ”
  &&  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )))
  F.
End WithCEnv.
End qsort_open_pair.
Module newgap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u64], u64)%ctype :=
  fun F =>
HoareFun ([u64], u64)%ctype
  (fun gap =>
  (“ (1 <= gap) ”
  &&  “ (gap <= (UINT64_MAX ÷ 10 )) ”
  &&  emp))
  (fun gap retval =>
(orp
  (“ (1 <= retval) ”
  &&  “ (retval <= gap) ”
  &&  “ (gap <= 1) ”
  &&  emp)
  (“ (1 <= retval) ”
  &&  “ (retval <= gap) ”
  &&  “ (retval < gap) ”
  &&  emp)))
  F.
End WithCEnv.
End newgap.
Module memswap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8; u64], void)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as p), ((_ as q), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (UCharArray.full p n left )
  **  (UCharArray.full q n right )))
  (fun '((_ as p), ((_ as q), (_ as n))) (_ : unit) =>
  ((UCharArray.full p n right )
  **  (UCharArray.full q n left )))
  F.
End WithCEnv.
End memswap.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.default.
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype := SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.pure_bytes.
End WithCEnv.
End qsort.
End Specs.

Module FnPtrSpec.
Module qsort_swap_elements.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_swap_elements" ) ) Specs.qsort_swap_elements.default.
End WithCEnv.
End qsort_swap_elements.
Module qsort_close_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_close_pair" ) ) Specs.qsort_close_pair.default.
End WithCEnv.
End qsort_close_pair.
Module qsort_open_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_open_pair" ) ) Specs.qsort_open_pair.default.
End WithCEnv.
End qsort_open_pair.
Module newgap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "newgap" ) ) Specs.newgap.default.
End WithCEnv.
End newgap.
Module memswap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memswap" ) ) Specs.memswap.default.
End WithCEnv.
End memswap.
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
