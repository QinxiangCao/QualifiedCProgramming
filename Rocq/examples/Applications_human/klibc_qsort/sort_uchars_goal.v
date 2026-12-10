From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_uchars_lib.
Local Open Scope sac.

Module Specs.
Module sort_uchars.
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
End sort_uchars.
Module cmp_uchar.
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
End cmp_uchar.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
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
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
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
End qsort.
End Specs.

Module FnPtrSpec.
Module sort_uchars.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_uchars" ) ) Specs.sort_uchars.default.
End sort_uchars.
Module cmp_uchar.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_uchar" ) ) Specs.cmp_uchar.default.
End cmp_uchar.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
Definition pure_bytes : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.pure_bytes.
End qsort.
End FnPtrSpec.

(*----- Function cmp_uchar -----*)

Definition cmp_uchar_safety_wit_1 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 255)) (PreH3 : (0 <= b)) (PreH4 : (b <= 255)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
|--
  “ ((a - b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a - b )) ”
.

Definition cmp_uchar_return_wit_1 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 255)) (PreH3 : (0 <= b)) (PreH4 : (b <= 255)),
  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
|--
  “ ((a - b ) = (a - b )) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 255) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 255) ”
  &&  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
.

(*----- Function sort_uchars -----*)

Definition sort_uchars_safety_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_uchars_return_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray.full base count result )
&&
(FnPtrSpec.cmp_uchar.default))
|--
  EX (result_2: (@list Z)) ,
  “ ((@Permutation Z) values result_2 ) ”
  &&  “ ((@Sorted Z) Z.le result_2 ) ”
  &&  (UCharArray.full base count result_2 )
.

Definition sort_uchars_partial_solve_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count = ((@Zlength Z) (values)))) (PreH2 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray.full base count values )
.

Definition sort_uchars_partial_solve_wit_2_pure :=
(
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@qsort_total_preorder Z) Z.le ) ”
&&
((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (((@Zlength Z) (values))) (1) (( &( "cmp_uchar" ) ))))
) \/
(
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@qsort_total_preorder Z) Z.le ) ”
&&
((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (((@Zlength Z) (values))) (1) (( &( "cmp_uchar" ) ))))
).

Definition sort_uchars_partial_solve_wit_2_pure_split_goal_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
  “ ((@qsort_total_preorder Z) Z.le ) ”
.

Definition sort_uchars_partial_solve_wit_2_aux :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ (0 < 1) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((count * 1 ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder Z) Z.le ) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (count) (1) (( &( "cmp_uchar" ) )))
&&
(FnPtrSpec.cmp_uchar.default)))
.

Definition sort_uchars_partial_solve_wit_2 := sort_uchars_partial_solve_wit_2_pure -> sort_uchars_partial_solve_wit_2_aux.

Definition sort_uchars_partial_solve_wit_3 :=
forall (values: (@list Z)) (base: Z) (count: Z) (result: (@list Z)) (sorted_rows: (@list (@list Z)))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
&&
(FnPtrSpec.cmp_uchar.default))
.

Definition sort_uchars_which_implies_wit_1 :=
(
forall (values: (@list Z)) (count: Z) (base: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  EX (rows: (@list (@list Z))) ,
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
) \/
(
forall (values: (@list Z)) (count: Z) (base: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  EX (rows: (@list (@list Z))) ,
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
).

Definition sort_uchars_which_implies_wit_2 :=
(
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
) \/
(
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
).

Definition sort_uchars_which_implies_wit_2_split_goal_spatial :=
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
.

(* Shallow FunAssertion specs for qsort. *)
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

Definition qsort_default_entail_pure_bytes :=
forall (A: Type) (repr: ((@list Z) -> (A -> Prop))) (le_2: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le_2 ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le_2) (base) (nmemb) (size) (compar))))
|--
EX (A_2: Type) (repr_2: ((@list Z) -> (A_2 -> Assertion))) (le_3: (A_2 -> (A_2 -> Prop))) (original_2: (@list A_2)) (rows_2: (@list (@list Z))) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A_2) (original_2))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A_2) le_3 ) ”
  &&  (UCharArray2.full base nmemb size rows_2 )
  **  ((@qsort_reprs A_2) repr_2 original_2 rows_2 )
&&
((@qsort_cmp_spec A_2) (repr_2) (le_3) (base) (nmemb) (size) (compar))))
  **
  (  (EX (result_2: (@list A_2))  (sorted_rows_2: (@list (@list Z))) ,
  “ ((@Permutation A_2) original_2 result_2 ) ”
  &&  “ ((@Sorted A_2) le_3 result_2 ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows_2 )
  **  ((@qsort_reprs A_2) repr_2 result_2 sorted_rows_2 ))
  -*
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le_2 result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
.

Module Type VC_Correct.


Axiom proof_of_cmp_uchar_safety_wit_1 : cmp_uchar_safety_wit_1.
Axiom proof_of_cmp_uchar_return_wit_1 : cmp_uchar_return_wit_1.
Axiom proof_of_sort_uchars_safety_wit_1 : sort_uchars_safety_wit_1.
Axiom proof_of_sort_uchars_return_wit_1 : sort_uchars_return_wit_1.
Axiom proof_of_sort_uchars_partial_solve_wit_1 : sort_uchars_partial_solve_wit_1.
Axiom proof_of_sort_uchars_partial_solve_wit_2_pure : sort_uchars_partial_solve_wit_2_pure.
Axiom proof_of_sort_uchars_partial_solve_wit_2 : sort_uchars_partial_solve_wit_2.
Axiom proof_of_sort_uchars_partial_solve_wit_3 : sort_uchars_partial_solve_wit_3.
Axiom proof_of_sort_uchars_which_implies_wit_1 : sort_uchars_which_implies_wit_1.
Axiom proof_of_sort_uchars_which_implies_wit_2 : sort_uchars_which_implies_wit_2.
Axiom proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.

End VC_Correct.
