From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_int_lib.
Local Open Scope sac.

Module Specs.
Module median_of_three.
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
End median_of_three.
Module sort_ints.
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
End sort_ints.
Module cmp_int.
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
End cmp_int.
Module qsort.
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
Module median_of_three.
Definition default : Assertion :=
  func_ptr_spec ( &( "median_of_three" ) ) Specs.median_of_three.default.
End median_of_three.
Module sort_ints.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_ints" ) ) Specs.sort_ints.default.
End sort_ints.
Module cmp_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_int" ) ) Specs.cmp_int.default.
End cmp_int.
Module qsort.
Definition int_ascending : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.int_ascending.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
Definition pure_bytes : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.pure_bytes.
End qsort.
End FnPtrSpec.

(*----- Function cmp_int -----*)

Definition cmp_int_safety_wit_1 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  ((( &( "right" ) )) # Int  |-> b)
  **  ((( &( "left" ) )) # Int  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_int_safety_wit_2 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  ((( &( "right" ) )) # Int  |-> b)
  **  ((( &( "left" ) )) # Int  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_int_safety_wit_3 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  ((( &( "right" ) )) # Int  |-> b)
  **  ((( &( "left" ) )) # Int  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_int_safety_wit_4 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a < b)) (PreH2 : (a > b)),
  ((( &( "right" ) )) # Int  |-> b)
  **  ((( &( "left" ) )) # Int  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ False ”
.

Definition cmp_int_return_wit_1 :=
(
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((0 - 0 ) = (Z.sgn ((a - b )))) ”
  &&  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ ((0 - 0 ) = (Z.sgn ((a - b )))) ”
  &&  emp
).

Definition cmp_int_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  ((0 - 0 ) = (Z.sgn ((a - b ))))
.

Definition cmp_int_return_wit_2 :=
(
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((0 - 1 ) = (Z.sgn ((a - b )))) ”
  &&  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ ((0 - 1 ) = (Z.sgn ((a - b )))) ”
  &&  emp
).

Definition cmp_int_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  ((0 - 1 ) = (Z.sgn ((a - b ))))
.

Definition cmp_int_return_wit_3 :=
(
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
|--
  “ ((1 - 0 ) = (Z.sgn ((a - b )))) ”
  &&  ((p) # Int  |-> a)
  **  ((q) # Int  |-> b)
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  TT && emp 
|--
  “ ((1 - 0 ) = (Z.sgn ((a - b )))) ”
  &&  emp
).

Definition cmp_int_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  ((1 - 0 ) = (Z.sgn ((a - b ))))
.

(*----- Function sort_ints -----*)

Definition sort_ints_return_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  (IntArray.full base count result )
&&
(FnPtrSpec.cmp_int.default))
|--
  EX (result_2: (@list Z)) ,
  “ ((@Permutation Z) values result_2 ) ”
  &&  “ ((@Sorted Z) Z.le result_2 ) ”
  &&  (IntArray.full base count result_2 )
.

Definition sort_ints_partial_solve_wit_1_pure :=
(
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "count" ) )) # UInt64  |-> count)
  **  (IntArray.full base count values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (count = ((@Zlength Z) (values))) ”
) \/
(
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "count" ) )) # UInt64  |-> count)
  **  (IntArray.full base count values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (count = ((@Zlength Z) (values))) ”
).

Definition sort_ints_partial_solve_wit_1_pure_split_goal_1 :=
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "count" ) )) # UInt64  |-> count)
  **  (IntArray.full base count values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (count = ((@Zlength Z) (values))) ”
.

Definition sort_ints_partial_solve_wit_1_aux :=
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
(  (IntArray.full base count values )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (( &( "cmp_int" ) ) = ( &( "cmp_int" ) )) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (IntArray.full base count values )
&&
((FnPtrSpec.cmp_int.default)
&&
(FnPtrSpec.cmp_int.default)))
.

Definition sort_ints_partial_solve_wit_1 := sort_ints_partial_solve_wit_1_pure -> sort_ints_partial_solve_wit_1_aux.

(*----- Function median_of_three -----*)

Definition median_of_three_safety_wit_1 :=
forall (values: (@list Z)) (base: Z) ,
  ((( &( "base" ) )) # Ptr  |-> base)
  **  (IntArray.full base 3 values )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition median_of_three_safety_wit_2 :=
forall (values: (@list Z)) (base: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )),
(  (IntArray.full base 3 result )
  **  ((( &( "base" ) )) # Ptr  |-> base)
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition median_of_three_return_wit_1 :=
forall (values: (@list Z)) (base: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )),
(  (IntArray.full base 3 result )
&&
(FnPtrSpec.cmp_int.default))
|--
  EX (result_2: (@list Z)) ,
  “ ((@Permutation Z) values result_2 ) ”
  &&  “ ((@Sorted Z) Z.le result_2 ) ”
  &&  “ ((Znth 1 result 0) = ((@Znth Z) (1) (result_2) (0))) ”
  &&  (IntArray.full base 3 result_2 )
.

Definition median_of_three_partial_solve_wit_1_pure :=
(
forall (values: (@list Z)) (base: Z) ,
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  (IntArray.full base 3 values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (3 = ((@Zlength Z) (values))) ”
) \/
(
forall (values: (@list Z)) (base: Z) ,
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  (IntArray.full base 3 values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (3 = ((@Zlength Z) (values))) ”
).

Definition median_of_three_partial_solve_wit_1_pure_split_goal_1 :=
forall (values: (@list Z)) (base: Z) ,
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  (IntArray.full base 3 values )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (3 = ((@Zlength Z) (values))) ”
.

Definition median_of_three_partial_solve_wit_1_aux :=
forall (values: (@list Z)) (base: Z) ,
(  (IntArray.full base 3 values )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (3 = ((@Zlength Z) (values))) ”
  &&  “ (3 <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (( &( "cmp_int" ) ) = ( &( "cmp_int" ) )) ”
  &&  (IntArray.full base 3 values )
&&
((FnPtrSpec.cmp_int.default)
&&
(FnPtrSpec.cmp_int.default)))
.

Definition median_of_three_partial_solve_wit_1 := median_of_three_partial_solve_wit_1_pure -> median_of_three_partial_solve_wit_1_aux.

Definition median_of_three_partial_solve_wit_2 :=
forall (values: (@list Z)) (base: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )),
(  (IntArray.full base 3 result )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (((base + (1 * sizeof(INT)))) # Int  |-> (Znth 1 result 0))
  **  (IntArray.missing_i base 1 0 3 result )
&&
(FnPtrSpec.cmp_int.default))
.

(* Shallow FunAssertion specs for qsort. *)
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

Definition qsort_pure_bytes_entail_int_ascending :=
forall (original: (@list Z)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
((  “ (size = sizeof(INT)) ”
  &&  “ (nmemb = ((@Zlength Z) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_int" ) )) ”
  &&  (IntArray.full base nmemb original )
&&
(FnPtrSpec.cmp_int.default)))
|--
EX (A: Type) (repr: ((@list Z) -> (A -> Prop))) (le_2: (A -> (A -> Prop))) (original_2: (@list A)) (rows: (@list (@list Z))) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original_2))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le_2 ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original_2 ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le_2) (base) (nmemb) (size) (compar))))
  **
  (  (EX (result_2: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original_2 result_2 ) ”
  &&  “ ((@Sorted A) le_2 result_2 ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result_2 ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows ))
  -*
  (EX (result: (@list Z)) ,
  “ ((@Permutation Z) original result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  (IntArray.full base nmemb result )))
.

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


Axiom proof_of_cmp_int_safety_wit_1 : cmp_int_safety_wit_1.
Axiom proof_of_cmp_int_safety_wit_2 : cmp_int_safety_wit_2.
Axiom proof_of_cmp_int_safety_wit_3 : cmp_int_safety_wit_3.
Axiom proof_of_cmp_int_safety_wit_4 : cmp_int_safety_wit_4.
Axiom proof_of_cmp_int_return_wit_1 : cmp_int_return_wit_1.
Axiom proof_of_cmp_int_return_wit_2 : cmp_int_return_wit_2.
Axiom proof_of_cmp_int_return_wit_3 : cmp_int_return_wit_3.
Axiom proof_of_sort_ints_return_wit_1 : sort_ints_return_wit_1.
Axiom proof_of_sort_ints_partial_solve_wit_1_pure : sort_ints_partial_solve_wit_1_pure.
Axiom proof_of_sort_ints_partial_solve_wit_1 : sort_ints_partial_solve_wit_1.
Axiom proof_of_median_of_three_safety_wit_1 : median_of_three_safety_wit_1.
Axiom proof_of_median_of_three_safety_wit_2 : median_of_three_safety_wit_2.
Axiom proof_of_median_of_three_return_wit_1 : median_of_three_return_wit_1.
Axiom proof_of_median_of_three_partial_solve_wit_1_pure : median_of_three_partial_solve_wit_1_pure.
Axiom proof_of_median_of_three_partial_solve_wit_1 : median_of_three_partial_solve_wit_1.
Axiom proof_of_median_of_three_partial_solve_wit_2 : median_of_three_partial_solve_wit_2.
Axiom proof_of_qsort_pure_bytes_entail_int_ascending : qsort_pure_bytes_entail_int_ascending.
Axiom proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.

End VC_Correct.
