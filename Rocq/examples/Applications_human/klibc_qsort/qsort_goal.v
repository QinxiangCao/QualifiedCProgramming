From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Local Open Scope sac.

Module Specs.
Module qsort_swap_elements.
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
End qsort_swap_elements.
Module qsort_close_pair.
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
End qsort_close_pair.
Module qsort_open_pair.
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
End qsort_open_pair.
Module newgap.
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
End newgap.
Module memswap.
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
End memswap.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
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
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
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
End qsort.
End Specs.

Module FnPtrSpec.
Module qsort_swap_elements.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_swap_elements" ) ) Specs.qsort_swap_elements.default.
End qsort_swap_elements.
Module qsort_close_pair.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_close_pair" ) ) Specs.qsort_close_pair.default.
End qsort_close_pair.
Module qsort_open_pair.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort_open_pair" ) ) Specs.qsort_open_pair.default.
End qsort_open_pair.
Module newgap.
Definition default : Assertion :=
  func_ptr_spec ( &( "newgap" ) ) Specs.newgap.default.
End newgap.
Module memswap.
Definition default : Assertion :=
  func_ptr_spec ( &( "memswap" ) ) Specs.memswap.default.
End memswap.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
Definition pure_bytes : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.pure_bytes.
End qsort.
End FnPtrSpec.

(*----- Function memswap -----*)

Definition memswap_safety_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (((@Zlength Z) (left)) = n)) (PreH3 : (((@Zlength Z) (right)) = n)),
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.full p n left )
  **  (UCharArray.full q n right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memswap_entail_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (((@Zlength Z) (left)) = n)) (PreH3 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full p n left )
  **  (UCharArray.full q n right )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (UCharArray.full p n (qsort_swap_progress (left) (right) (0) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (0) (n)) )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (((@Zlength Z) (left)) = n)) (PreH3 : (((@Zlength Z) (right)) = n)),
  TT && emp 
|--
  “ (left = (qsort_swap_progress (left) (right) (0) (n))) ”
  &&  “ (right = (qsort_swap_progress (right) (left) (0) (n))) ”
  &&  emp
).

Definition memswap_entail_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (((@Zlength Z) (left)) = n)) (PreH3 : (((@Zlength Z) (right)) = n)),
  (left = (qsort_swap_progress (left) (right) (0) (n)))
.

Definition memswap_entail_wit_1_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (((@Zlength Z) (left)) = n)) (PreH3 : (((@Zlength Z) (right)) = n)),
  (right = (qsort_swap_progress (right) (left) (0) (n)))
.

Definition memswap_entail_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full q n ((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (left) (right) (i) (n)) 0)) ((qsort_swap_progress (right) (left) (i) (n)))) )
  **  (UCharArray.full p n ((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (right) (left) (i) (n)) 0)) ((qsort_swap_progress (left) (right) (i) (n)))) )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (UCharArray.full p n (qsort_swap_progress (left) (right) ((i + 1 )) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) ((i + 1 )) (n)) )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  TT && emp 
|--
  “ (((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (left) (right) (i) (n)) 0)) ((qsort_swap_progress (right) (left) (i) (n)))) = (qsort_swap_progress (right) (left) ((i + 1 )) (n))) ”
  &&  “ (((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (right) (left) (i) (n)) 0)) ((qsort_swap_progress (left) (right) (i) (n)))) = (qsort_swap_progress (left) (right) ((i + 1 )) (n))) ”
  &&  emp
).

Definition memswap_entail_wit_2_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (left) (right) (i) (n)) 0)) ((qsort_swap_progress (right) (left) (i) (n)))) = (qsort_swap_progress (right) (left) ((i + 1 )) (n)))
.

Definition memswap_entail_wit_2_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (right) (left) (i) (n)) 0)) ((qsort_swap_progress (left) (right) (i) (n)))) = (qsort_swap_progress (left) (right) ((i + 1 )) (n)))
.

Definition memswap_return_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full p n (qsort_swap_progress (left) (right) (i) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
|--
  (UCharArray.full p n right )
  **  (UCharArray.full q n left )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  TT && emp 
|--
  “ ((qsort_swap_progress (left) (right) (i) (n)) = right) ”
  &&  “ ((qsort_swap_progress (right) (left) (i) (n)) = left) ”
  &&  emp
).

Definition memswap_return_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  ((qsort_swap_progress (left) (right) (i) (n)) = right)
.

Definition memswap_return_wit_1_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  ((qsort_swap_progress (right) (left) (i) (n)) = left)
.

Definition memswap_partial_solve_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full p n (qsort_swap_progress (left) (right) (i) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (((p + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i (qsort_swap_progress (left) (right) (i) (n)) 0))
  **  (UCharArray.missing_i p i 0 n (qsort_swap_progress (left) (right) (i) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
.

Definition memswap_partial_solve_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full p n (qsort_swap_progress (left) (right) (i) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (((q + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i (qsort_swap_progress (right) (left) (i) (n)) 0))
  **  (UCharArray.missing_i q i 0 n (qsort_swap_progress (right) (left) (i) (n)) )
  **  (UCharArray.full p n (qsort_swap_progress (left) (right) (i) (n)) )
.

Definition memswap_partial_solve_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
  **  (UCharArray.full p n (qsort_swap_progress (left) (right) (i) (n)) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (((p + (i * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i p i 0 n (qsort_swap_progress (left) (right) (i) (n)) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
.

Definition memswap_partial_solve_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (p: Z) (q: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (left)) = n)) (PreH5 : (((@Zlength Z) (right)) = n)),
  (UCharArray.full p n ((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (right) (left) (i) (n)) 0)) ((qsort_swap_progress (left) (right) (i) (n)))) )
  **  (UCharArray.full q n (qsort_swap_progress (right) (left) (i) (n)) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left)) = n) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (((q + (i * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i q i 0 n (qsort_swap_progress (right) (left) (i) (n)) )
  **  (UCharArray.full p n ((@replace_Znth Z) (i) ((Znth i (qsort_swap_progress (right) (left) (i) (n)) 0)) ((qsort_swap_progress (left) (right) (i) (n)))) )
.

(*----- Function newgap -----*)

Definition newgap_safety_wit_1 :=
forall (gap: Z)  (PreH1 : (1 <= gap)) (PreH2 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> gap)
|--
  “ (13 <> 0) ”
.

Definition newgap_safety_wit_2 :=
forall (gap: Z)  (PreH1 : (1 <= gap)) (PreH2 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> gap)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition newgap_safety_wit_3 :=
forall (gap: Z)  (PreH1 : (1 <= gap)) (PreH2 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> gap)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition newgap_safety_wit_4 :=
forall (gap: Z)  (PreH1 : (1 <= gap)) (PreH2 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition newgap_safety_wit_5 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition newgap_safety_wit_6 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition newgap_safety_wit_7 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition newgap_safety_wit_8 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> 11)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition newgap_safety_wit_9 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> 11)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition newgap_safety_wit_10 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) <> 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition newgap_safety_wit_11 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) < 1)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 10)) (PreH3 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH4 : (1 <= gap)) (PreH5 : (gap <= (UINT64_MAX ÷ 10 ))),
  ((( &( "gap" ) )) # UInt64  |-> ((gap * 10 ) ÷ 13 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition newgap_return_wit_1 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) < 1)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 10)) (PreH3 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH4 : (1 <= gap)) (PreH5 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  (“ (1 <= 1) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1) ”
  &&  emp)
  ||
  (“ (1 <= 1) ”
  &&  “ (1 <= gap) ”
  &&  “ (1 < gap) ”
  &&  emp)
.

Definition newgap_return_wit_2 :=
(
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  “ (1 <= 11) ”
  &&  “ (11 <= gap) ”
  &&  “ (11 < gap) ”
  &&  emp
) \/
(
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  “ (11 < gap) ”
  &&  “ (11 <= gap) ”
  &&  emp
).

Definition newgap_return_wit_2_split_goal_1 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  (11 < gap)
.

Definition newgap_return_wit_2_split_goal_2 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 9)) (PreH2 : (1 <= gap)) (PreH3 : (gap <= (UINT64_MAX ÷ 10 ))),
  (11 <= gap)
.

Definition newgap_return_wit_3 :=
(
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  “ (1 <= 11) ”
  &&  “ (11 <= gap) ”
  &&  “ (11 < gap) ”
  &&  emp
) \/
(
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  “ (11 < gap) ”
  &&  “ (11 <= gap) ”
  &&  emp
).

Definition newgap_return_wit_3_split_goal_1 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  (11 < gap)
.

Definition newgap_return_wit_3_split_goal_2 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) = 10)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH3 : (1 <= gap)) (PreH4 : (gap <= (UINT64_MAX ÷ 10 ))),
  (11 <= gap)
.

Definition newgap_return_wit_4 :=
forall (gap: Z)  (PreH1 : (((gap * 10 ) ÷ 13 ) >= 1)) (PreH2 : (((gap * 10 ) ÷ 13 ) <> 10)) (PreH3 : (((gap * 10 ) ÷ 13 ) <> 9)) (PreH4 : (1 <= gap)) (PreH5 : (gap <= (UINT64_MAX ÷ 10 ))),
  TT && emp 
|--
  (“ (1 <= ((gap * 10 ) ÷ 13 )) ”
  &&  “ (((gap * 10 ) ÷ 13 ) <= gap) ”
  &&  “ (gap <= 1) ”
  &&  emp)
  ||
  (“ (1 <= ((gap * 10 ) ÷ 13 )) ”
  &&  “ (((gap * 10 ) ÷ 13 ) <= gap) ”
  &&  “ (((gap * 10 ) ÷ 13 ) < gap) ”
  &&  emp)
.

(*----- Function qsort_open_pair -----*)

Definition qsort_open_pair_return_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (values: (@list A)) (rows: (@list (@list Z))) (base: Z) (size: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < ((@Zlength A) (values)))),
  (UCharArray2.full base ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs A) repr values rows )
|--
  EX (a: A)  (b: A) ,
  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values j b ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values))) ”
  &&  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (values: (@list A)) (rows: (@list (@list Z))) (base: Z) (size: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < ((@Zlength A) (values)))),
  (UCharArray2.full base ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs A) repr values rows )
|--
  EX (a: A)  (b: A) ,
  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values j b ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values))) ”
  &&  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )
).

(*----- Function qsort_close_pair -----*)

Definition qsort_close_pair_return_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (values: (@list A)) (rows: (@list (@list Z))) (a: A) (b: A) (base: Z) (size: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < ((@Zlength A) (values)))) (PreH4 : (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values)))),
  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )
|--
  EX (sorted_rows: (@list (@list Z))) ,
  (UCharArray2.full base ((@Zlength A) (values)) size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) (j) (a) (b)) sorted_rows )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (values: (@list A)) (rows: (@list (@list Z))) (a: A) (b: A) (base: Z) (size: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < ((@Zlength A) (values)))) (PreH4 : (((@Zlength (@list Z)) (rows)) = ((@Zlength A) (values)))),
  (UCharArray2.missing base ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) 0 ((@Zlength A) (values)) size rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) (j) ((@nil Z))))) values rows )
  **  ((@qsort_element_at A) repr (base + ((i * size ) * sizeof(UCHAR))) size a )
  **  ((@qsort_element_at A) repr (base + ((j * size ) * sizeof(UCHAR))) size b )
|--
  EX (sorted_rows: (@list (@list Z))) ,
  (UCharArray2.full base ((@Zlength A) (values)) size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) (j) (a) (b)) sorted_rows )
).

(*----- Function qsort_swap_elements -----*)

Definition qsort_swap_elements_return_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (p: Z) (q: Z) (size: Z) (left: (@list Z)) (right: (@list Z))  (PreH1 : (0 <= size)) (PreH2 : (((@Zlength Z) (left)) = size)) (PreH3 : (((@Zlength Z) (right)) = size)),
  (UCharArray.full p size right )
  **  (UCharArray.full q size left )
  **  (repr left a )
  **  (repr right b )
|--
  ((@qsort_element_at A) repr p size b )
  **  ((@qsort_element_at A) repr q size a )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (p: Z) (q: Z) (size: Z) (left: (@list Z)) (right: (@list Z))  (PreH1 : (0 <= size)) (PreH2 : (((@Zlength Z) (left)) = size)) (PreH3 : (((@Zlength Z) (right)) = size)),
  (UCharArray.full p size right )
  **  (UCharArray.full q size left )
  **  (repr left a )
  **  (repr right b )
|--
  ((@qsort_element_at A) repr p size b )
  **  ((@qsort_element_at A) repr q size a )
).

Definition qsort_swap_elements_return_wit_1_split_goal_spatial :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (p: Z) (q: Z) (size: Z) (left: (@list Z)) (right: (@list Z))  (PreH1 : (0 <= size)) (PreH2 : (((@Zlength Z) (left)) = size)) (PreH3 : (((@Zlength Z) (right)) = size)),
  (UCharArray.full p size right )
  **  (UCharArray.full q size left )
  **  (repr left a )
  **  (repr right b )
|--
  ((@qsort_element_at A) repr p size b )
  **  ((@qsort_element_at A) repr q size a )
.

Definition qsort_swap_elements_partial_solve_wit_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (p: Z) (q: Z) (size: Z) ,
  ((@qsort_element_at A) repr p size a )
  **  ((@qsort_element_at A) repr q size b )
|--
  ((@qsort_element_at A) repr p size a )
  **  ((@qsort_element_at A) repr q size b )
.

Definition qsort_swap_elements_partial_solve_wit_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (p: Z) (q: Z) (size: Z) (left: (@list Z)) (right: (@list Z))  (PreH1 : (0 <= size)) (PreH2 : (((@Zlength Z) (left)) = size)) (PreH3 : (((@Zlength Z) (right)) = size)),
  (UCharArray.full p size left )
  **  (UCharArray.full q size right )
  **  (repr left a )
  **  (repr right b )
|--
  “ (0 <= size) ”
  &&  “ (((@Zlength Z) (left)) = size) ”
  &&  “ (((@Zlength Z) (right)) = size) ”
  &&  “ (0 <= size) ”
  &&  “ (((@Zlength Z) (left)) = size) ”
  &&  “ (((@Zlength Z) (right)) = size) ”
  &&  (UCharArray.full p size left )
  **  (UCharArray.full q size right )
  **  (repr left a )
  **  (repr right b )
.

Definition qsort_swap_elements_which_implies_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (size: Z) (p: Z) (q: Z) ,
  ((@qsort_element_at A) repr p size a )
  **  ((@qsort_element_at A) repr q size b )
|--
  EX (left: (@list Z))  (right: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (((@Zlength Z) (left)) = size) ”
  &&  “ (((@Zlength Z) (right)) = size) ”
  &&  (UCharArray.full p size left )
  **  (UCharArray.full q size right )
  **  (repr left a )
  **  (repr right b )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (a: A) (b: A) (size: Z) (p: Z) (q: Z) ,
  ((@qsort_element_at A) repr p size a )
  **  ((@qsort_element_at A) repr q size b )
|--
  EX (left: (@list Z))  (right: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (((@Zlength Z) (left)) = size) ”
  &&  “ (((@Zlength Z) (right)) = size) ”
  &&  (UCharArray.full p size left )
  **  (UCharArray.full q size right )
  **  (repr left a )
  **  (repr right b )
).

(*----- Function qsort -----*)

Definition qsort_safety_wit_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z)))  (PreH1 : (slot_base = base)) (PreH2 : (bytes = slot_base)) (PreH3 : (slot_size = size)) (PreH4 : (slot_count = nmemb)) (PreH5 : ((@qsort_total_preorder A) le )) (PreH6 : (1 <= gap)) (PreH7 : (gap <= slot_count)) (PreH8 : (0 < slot_size)) (PreH9 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH10 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH11 : (((@Zlength A) (values)) = slot_count)) (PreH12 : ((@Permutation A) original values )),
(  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition qsort_safety_wit_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (gap <= 1)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  ((( &( "swapped" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> retval)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qsort_safety_wit_3 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (retval < gap)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  ((( &( "swapped" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> retval)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qsort_safety_wit_4 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (gap <= 1)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "swapped" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> retval)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qsort_safety_wit_5 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (retval < gap)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "swapped" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> retval)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qsort_safety_wit_6 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z)  (PreH1 : ((@qsort_comparison A) le a b retval )) (PreH2 : ((@qsort_at A) values i a )) (PreH3 : ((@qsort_at A) values (i + gap ) b )) (PreH4 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH5 : (i < (slot_count - gap ))) (PreH6 : (slot_base = base)) (PreH7 : (bytes = slot_base)) (PreH8 : (slot_size = size)) (PreH9 : (slot_count = nmemb)) (PreH10 : ((@qsort_total_preorder A) le )) (PreH11 : (1 <= gap)) (PreH12 : (gap <= slot_count)) (PreH13 : (0 < slot_size)) (PreH14 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH15 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= (slot_count - gap ))) (PreH18 : (((@Zlength A) (values)) = slot_count)) (PreH19 : ((@Permutation A) original values )) (PreH20 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((( &( "order" ) )) # Int  |-> retval)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qsort_safety_wit_7 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z) (sorted_rows: (@list (@list Z)))  (PreH1 : (retval > 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) ((i + gap )) (b) (a)) sorted_rows )
  **  ((( &( "order" ) )) # Int  |-> retval)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition qsort_safety_wit_8 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (i: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (swapped: Z)  (PreH1 : (i >= (slot_count - gap ))) (PreH2 : (slot_base = base)) (PreH3 : (bytes = slot_base)) (PreH4 : (slot_size = size)) (PreH5 : (slot_count = nmemb)) (PreH6 : ((@qsort_total_preorder A) le )) (PreH7 : (1 <= gap)) (PreH8 : (gap <= slot_count)) (PreH9 : (0 < slot_size)) (PreH10 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH11 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= (slot_count - gap ))) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )) (PreH16 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition qsort_entail_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z)  (PreH1 : (slot_base = base)) (PreH2 : (slot_count = nmemb)) (PreH3 : (slot_size = size)) (PreH4 : (nmemb <> 0)) (PreH5 : (0 < size)) (PreH6 : (nmemb = ((@Zlength A) (original)))) (PreH7 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH8 : ((nmemb * size ) <= UINT64_MAX)) (PreH9 : ((@qsort_total_preorder A) le )),
(  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "nmemb" ) )) # UInt64  |-> nmemb)
  **  ((( &( "size" ) )) # UInt64  |-> size)
  **  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
(((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar))))
|--
  EX (values: (@list A))  (current_rows: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (base = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= nmemb) ”
  &&  “ (nmemb <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z)  (PreH1 : (slot_base = base)) (PreH2 : (slot_count = nmemb)) (PreH3 : (slot_size = size)) (PreH4 : (nmemb <> 0)) (PreH5 : (0 < size)) (PreH6 : (nmemb = ((@Zlength A) (original)))) (PreH7 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH8 : ((nmemb * size ) <= UINT64_MAX)) (PreH9 : ((@qsort_total_preorder A) le )),
(  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
(((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar))))
|--
  EX (values: (@list A))  (current_rows: (@list (@list Z))) ,
(  “ (size = slot_size) ”
  &&  “ (nmemb = slot_count) ”
  &&  “ (base = slot_base) ”
  &&  “ (slot_base = base) ”
  &&  “ (base = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= nmemb) ”
  &&  “ (nmemb <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
).

Definition qsort_entail_wit_2_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (gap <= 1)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (slot_count - retval )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values_2 0 )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (gap <= 1)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values 0 )) ”
  &&  emp
).

Definition qsort_entail_wit_2_1_split_goal_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (gap <= 1)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
  (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values 0 ))
.

Definition qsort_entail_wit_2_2 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (retval < gap)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (slot_count - retval )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values_2 0 )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (retval < gap)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values 0 )) ”
  &&  emp
).

Definition qsort_entail_wit_2_2_split_goal_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= gap)) (PreH3 : (retval < gap)) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )),
  (((retval = 1) /\ (0 = 0)) -> ((@qsort_prefix_ordered A) le values 0 ))
.

Definition qsort_entail_wit_3 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (i < (slot_count - gap ))) (PreH2 : (slot_base = base)) (PreH3 : (bytes = slot_base)) (PreH4 : (slot_size = size)) (PreH5 : (slot_count = nmemb)) (PreH6 : ((@qsort_total_preorder A) le )) (PreH7 : (1 <= gap)) (PreH8 : (gap <= slot_count)) (PreH9 : (0 < slot_size)) (PreH10 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH11 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= (slot_count - gap ))) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )) (PreH16 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "p2" ) )) # Ptr  |-> (bytes + ((unsigned_last_nbits (((i + gap ) * slot_size )) (64)) * sizeof(UCHAR))))
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((unsigned_last_nbits ((i * slot_size )) (64)) * sizeof(UCHAR))))
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  “ ((bytes + ((i * slot_size ) * sizeof(UCHAR))) = (bytes + ((i * slot_size ) * sizeof(UCHAR)))) ”
  &&  “ ((bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) = (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR)))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (i < (slot_count - gap ))) (PreH2 : (slot_base = base)) (PreH3 : (bytes = slot_base)) (PreH4 : (slot_size = size)) (PreH5 : (slot_count = nmemb)) (PreH6 : ((@qsort_total_preorder A) le )) (PreH7 : (1 <= gap)) (PreH8 : (gap <= slot_count)) (PreH9 : (0 < slot_size)) (PreH10 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH11 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= (slot_count - gap ))) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )) (PreH16 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  “ ((base + ((unsigned_last_nbits (((i + gap ) * size )) (64)) * sizeof(UCHAR))) = (base + (((i + gap ) * size ) * sizeof(UCHAR)))) ”
  &&  “ ((base + ((unsigned_last_nbits ((i * size )) (64)) * sizeof(UCHAR))) = (base + ((i * size ) * sizeof(UCHAR)))) ”
  &&  emp
).

Definition qsort_entail_wit_3_split_goal_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (i < (slot_count - gap ))) (PreH2 : (slot_base = base)) (PreH3 : (bytes = slot_base)) (PreH4 : (slot_size = size)) (PreH5 : (slot_count = nmemb)) (PreH6 : ((@qsort_total_preorder A) le )) (PreH7 : (1 <= gap)) (PreH8 : (gap <= slot_count)) (PreH9 : (0 < slot_size)) (PreH10 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH11 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= (slot_count - gap ))) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )) (PreH16 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
  ((base + ((unsigned_last_nbits (((i + gap ) * size )) (64)) * sizeof(UCHAR))) = (base + (((i + gap ) * size ) * sizeof(UCHAR))))
.

Definition qsort_entail_wit_3_split_goal_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (i < (slot_count - gap ))) (PreH2 : (slot_base = base)) (PreH3 : (bytes = slot_base)) (PreH4 : (slot_size = size)) (PreH5 : (slot_count = nmemb)) (PreH6 : ((@qsort_total_preorder A) le )) (PreH7 : (1 <= gap)) (PreH8 : (gap <= slot_count)) (PreH9 : (0 < slot_size)) (PreH10 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH11 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= (slot_count - gap ))) (PreH14 : (((@Zlength A) (values)) = slot_count)) (PreH15 : ((@Permutation A) original values )) (PreH16 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
  ((base + ((unsigned_last_nbits ((i * size )) (64)) * sizeof(UCHAR))) = (base + ((i * size ) * sizeof(UCHAR))))
.

Definition qsort_entail_wit_4_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z) (sorted_rows: (@list (@list Z)))  (PreH1 : (retval > 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) ((i + gap )) (b) (a)) sorted_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((gap = 1) /\ (1 = 0)) -> ((@qsort_prefix_ordered A) le values_2 (i + 1 ) )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z) (sorted_rows: (@list (@list Z)))  (PreH1 : (retval > 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) ((i + gap )) (b) (a)) sorted_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((gap = 1) /\ (1 = 0)) -> ((@qsort_prefix_ordered A) le values_2 (i + 1 ) )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
).

Definition qsort_entail_wit_4_2 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z) (sorted_rows: (@list (@list Z)))  (PreH1 : (retval <= 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) ((i + gap )) (a) (b)) sorted_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values_2 (i + 1 ) )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z) (sorted_rows: (@list (@list Z)))  (PreH1 : (retval <= 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size sorted_rows )
  **  ((@qsort_reprs A) repr ((@qsort_replace_pair A) (values) (i) ((i + gap )) (a) (b)) sorted_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values_2 (i + 1 ) )) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
).

Definition qsort_entail_wit_5_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (i: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (swapped: Z)  (PreH1 : (gap <> 1)) (PreH2 : (i >= (slot_count - gap ))) (PreH3 : (slot_base = base)) (PreH4 : (bytes = slot_base)) (PreH5 : (slot_size = size)) (PreH6 : (slot_count = nmemb)) (PreH7 : ((@qsort_total_preorder A) le )) (PreH8 : (1 <= gap)) (PreH9 : (gap <= slot_count)) (PreH10 : (0 < slot_size)) (PreH11 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH12 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i <= (slot_count - gap ))) (PreH15 : (((@Zlength A) (values)) = slot_count)) (PreH16 : ((@Permutation A) original values )) (PreH17 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
.

Definition qsort_entail_wit_5_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (i: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (swapped: Z)  (PreH1 : (swapped <> 0)) (PreH2 : (gap = 1)) (PreH3 : (i >= (slot_count - gap ))) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= (slot_count - gap ))) (PreH16 : (((@Zlength A) (values)) = slot_count)) (PreH17 : ((@Permutation A) original values )) (PreH18 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (values_2: (@list A))  (current_rows_2: (@list (@list Z))) ,
(  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (((@Zlength A) (values_2)) = slot_count) ”
  &&  “ ((@Permutation A) original values_2 ) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values_2)) slot_size current_rows_2 )
  **  ((@qsort_reprs A) repr values_2 current_rows_2 )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
.

Definition qsort_return_wit_1 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (i: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (swapped: Z)  (PreH1 : (swapped = 0)) (PreH2 : (gap = 1)) (PreH3 : (i >= (slot_count - gap ))) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= (slot_count - gap ))) (PreH16 : (((@Zlength A) (values)) = slot_count)) (PreH17 : ((@Permutation A) original values )) (PreH18 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (i: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (swapped: Z)  (PreH1 : (swapped = 0)) (PreH2 : (gap = 1)) (PreH3 : (i >= (slot_count - gap ))) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= (slot_count - gap ))) (PreH16 : (((@Zlength A) (values)) = slot_count)) (PreH17 : ((@Permutation A) original values )) (PreH18 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
  EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )
).

Definition qsort_return_wit_2 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z)  (PreH1 : (nmemb = 0)) (PreH2 : (0 < size)) (PreH3 : (nmemb = ((@Zlength A) (original)))) (PreH4 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH5 : ((nmemb * size ) <= UINT64_MAX)) (PreH6 : ((@qsort_total_preorder A) le )),
(  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))
|--
  EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z)  (PreH1 : (nmemb = 0)) (PreH2 : (0 < size)) (PreH3 : (nmemb = ((@Zlength A) (original)))) (PreH4 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH5 : ((nmemb * size ) <= UINT64_MAX)) (PreH6 : ((@qsort_total_preorder A) le )),
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))
|--
  “ ((@Sorted A) le original ) ”
  &&  “ ((@Permutation A) original original ) ”
  &&  emp
).

Definition qsort_return_wit_2_split_goal_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z)  (PreH1 : (nmemb = 0)) (PreH2 : (0 < size)) (PreH3 : (nmemb = ((@Zlength A) (original)))) (PreH4 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH5 : ((nmemb * size ) <= UINT64_MAX)) (PreH6 : ((@qsort_total_preorder A) le )),
  ((@Sorted A) le original )
.

Definition qsort_return_wit_2_split_goal_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z)  (PreH1 : (nmemb = 0)) (PreH2 : (0 < size)) (PreH3 : (nmemb = ((@Zlength A) (original)))) (PreH4 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH5 : ((nmemb * size ) <= UINT64_MAX)) (PreH6 : ((@qsort_total_preorder A) le )),
  ((@Permutation A) original original )
.

Definition qsort_partial_solve_wit_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z)  (PreH1 : (nmemb <> 0)) (PreH2 : (0 < size)) (PreH3 : (nmemb = ((@Zlength A) (original)))) (PreH4 : (nmemb <= (UINT64_MAX ÷ 10 ))) (PreH5 : ((nmemb * size ) <= UINT64_MAX)) (PreH6 : ((@qsort_total_preorder A) le )),
(  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))
|--
(  “ (nmemb <> 0) ”
  &&  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
(((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar))
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar))))
.

Definition qsort_partial_solve_wit_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (bytes: Z) (gap: Z) (values: (@list A)) (current_rows: (@list (@list Z)))  (PreH1 : (slot_base = base)) (PreH2 : (bytes = slot_base)) (PreH3 : (slot_size = size)) (PreH4 : (slot_count = nmemb)) (PreH5 : ((@qsort_total_preorder A) le )) (PreH6 : (1 <= gap)) (PreH7 : (gap <= slot_count)) (PreH8 : (0 < slot_size)) (PreH9 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH10 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH11 : (((@Zlength A) (values)) = slot_count)) (PreH12 : ((@Permutation A) original values )),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  “ (1 <= gap) ”
  &&  “ (gap <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
.

Definition qsort_partial_solve_wit_3 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : ((bytes + ((i * slot_size ) * sizeof(UCHAR))) = (bytes + ((i * slot_size ) * sizeof(UCHAR))))) (PreH2 : ((bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) = (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))) (PreH3 : (i < (slot_count - gap ))) (PreH4 : (slot_base = base)) (PreH5 : (bytes = slot_base)) (PreH6 : (slot_size = size)) (PreH7 : (slot_count = nmemb)) (PreH8 : ((@qsort_total_preorder A) le )) (PreH9 : (1 <= gap)) (PreH10 : (gap <= slot_count)) (PreH11 : (0 < slot_size)) (PreH12 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH13 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= (slot_count - gap ))) (PreH16 : (((@Zlength A) (values)) = slot_count)) (PreH17 : ((@Permutation A) original values )) (PreH18 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.full slot_base ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  “ (0 <= i) ”
  &&  “ (i < (i + gap )) ”
  &&  “ ((i + gap ) < ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  (UCharArray2.full bytes ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs A) repr values current_rows )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
.

Definition qsort_partial_solve_wit_4 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : ((@qsort_at A) values i a )) (PreH2 : ((@qsort_at A) values (i + gap ) b )) (PreH3 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH4 : (i < (slot_count - gap ))) (PreH5 : (slot_base = base)) (PreH6 : (bytes = slot_base)) (PreH7 : (slot_size = size)) (PreH8 : (slot_count = nmemb)) (PreH9 : ((@qsort_total_preorder A) le )) (PreH10 : (1 <= gap)) (PreH11 : (gap <= slot_count)) (PreH12 : (0 < slot_size)) (PreH13 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH14 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= (slot_count - gap ))) (PreH17 : (((@Zlength A) (values)) = slot_count)) (PreH18 : ((@Permutation A) original values )) (PreH19 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values (i + gap ) b ) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
&&
(((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
.

Definition qsort_partial_solve_wit_5_pure :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : ((@qsort_at A) values i a )) (PreH2 : ((@qsort_at A) values (i + gap ) b )) (PreH3 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH4 : (i < (slot_count - gap ))) (PreH5 : (slot_base = base)) (PreH6 : (bytes = slot_base)) (PreH7 : (slot_size = size)) (PreH8 : (slot_count = nmemb)) (PreH9 : ((@qsort_total_preorder A) le )) (PreH10 : (1 <= gap)) (PreH11 : (gap <= slot_count)) (PreH12 : (0 < slot_size)) (PreH13 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH14 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= (slot_count - gap ))) (PreH17 : (((@Zlength A) (values)) = slot_count)) (PreH18 : ((@Permutation A) original values )) (PreH19 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "order" ) )) # Int  |->_)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (qsort_slot_address base nmemb size (base + (((i + gap ) * size ) * sizeof(UCHAR))) ) ”
  &&  “ (qsort_slot_address base nmemb size (base + ((i * size ) * sizeof(UCHAR))) ) ”
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (gap <= UINT64_MAX)) (PreH2 : (slot_count <= UINT64_MAX)) (PreH3 : (slot_size <= UINT64_MAX)) (PreH4 : ((i + gap ) <= UINT64_MAX)) (PreH5 : (i <= UINT64_MAX)) (PreH6 : (gap >= 0)) (PreH7 : (slot_count >= 0)) (PreH8 : (slot_size >= 0)) (PreH9 : ((i + gap ) >= 0)) (PreH10 : (i >= 0)) (PreH11 : (swapped <= INT_MAX)) (PreH12 : (swapped >= INT_MIN)) (PreH13 : ((@qsort_at A) values i a )) (PreH14 : ((@qsort_at A) values (i + gap ) b )) (PreH15 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH16 : (i < (slot_count - gap ))) (PreH17 : (slot_base = base)) (PreH18 : (bytes = slot_base)) (PreH19 : (slot_size = size)) (PreH20 : (slot_count = nmemb)) (PreH21 : ((@qsort_total_preorder A) le )) (PreH22 : (1 <= gap)) (PreH23 : (gap <= slot_count)) (PreH24 : (0 < slot_size)) (PreH25 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH26 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH27 : (0 <= i)) (PreH28 : (i <= (slot_count - gap ))) (PreH29 : (((@Zlength A) (values)) = slot_count)) (PreH30 : ((@Permutation A) original values )) (PreH31 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "order" ) )) # Int  |->_)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (qsort_slot_address base nmemb size (base + ((i * size ) * sizeof(UCHAR))) ) ”
  &&  “ (qsort_slot_address base nmemb size (base + (((i + gap ) * size ) * sizeof(UCHAR))) ) ”
).

Definition qsort_partial_solve_wit_5_pure_split_goal_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (gap <= UINT64_MAX)) (PreH2 : (slot_count <= UINT64_MAX)) (PreH3 : (slot_size <= UINT64_MAX)) (PreH4 : ((i + gap ) <= UINT64_MAX)) (PreH5 : (i <= UINT64_MAX)) (PreH6 : (gap >= 0)) (PreH7 : (slot_count >= 0)) (PreH8 : (slot_size >= 0)) (PreH9 : ((i + gap ) >= 0)) (PreH10 : (i >= 0)) (PreH11 : (swapped <= INT_MAX)) (PreH12 : (swapped >= INT_MIN)) (PreH13 : ((@qsort_at A) values i a )) (PreH14 : ((@qsort_at A) values (i + gap ) b )) (PreH15 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH16 : (i < (slot_count - gap ))) (PreH17 : (slot_base = base)) (PreH18 : (bytes = slot_base)) (PreH19 : (slot_size = size)) (PreH20 : (slot_count = nmemb)) (PreH21 : ((@qsort_total_preorder A) le )) (PreH22 : (1 <= gap)) (PreH23 : (gap <= slot_count)) (PreH24 : (0 < slot_size)) (PreH25 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH26 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH27 : (0 <= i)) (PreH28 : (i <= (slot_count - gap ))) (PreH29 : (((@Zlength A) (values)) = slot_count)) (PreH30 : ((@Permutation A) original values )) (PreH31 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "order" ) )) # Int  |->_)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (qsort_slot_address base nmemb size (base + ((i * size ) * sizeof(UCHAR))) ) ”
.

Definition qsort_partial_solve_wit_5_pure_split_goal_2 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : (gap <= UINT64_MAX)) (PreH2 : (slot_count <= UINT64_MAX)) (PreH3 : (slot_size <= UINT64_MAX)) (PreH4 : ((i + gap ) <= UINT64_MAX)) (PreH5 : (i <= UINT64_MAX)) (PreH6 : (gap >= 0)) (PreH7 : (slot_count >= 0)) (PreH8 : (slot_size >= 0)) (PreH9 : ((i + gap ) >= 0)) (PreH10 : (i >= 0)) (PreH11 : (swapped <= INT_MAX)) (PreH12 : (swapped >= INT_MIN)) (PreH13 : ((@qsort_at A) values i a )) (PreH14 : ((@qsort_at A) values (i + gap ) b )) (PreH15 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH16 : (i < (slot_count - gap ))) (PreH17 : (slot_base = base)) (PreH18 : (bytes = slot_base)) (PreH19 : (slot_size = size)) (PreH20 : (slot_count = nmemb)) (PreH21 : ((@qsort_total_preorder A) le )) (PreH22 : (1 <= gap)) (PreH23 : (gap <= slot_count)) (PreH24 : (0 < slot_size)) (PreH25 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH26 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH27 : (0 <= i)) (PreH28 : (i <= (slot_count - gap ))) (PreH29 : (((@Zlength A) (values)) = slot_count)) (PreH30 : ((@Permutation A) original values )) (PreH31 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((( &( "order" ) )) # Int  |->_)
  **  ((( &( "compar" ) )) # Ptr  |-> compar)
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((( &( "p1" ) )) # Ptr  |-> (bytes + ((i * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "bytes" ) )) # Ptr  |-> bytes)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "p2" ) )) # Ptr  |-> (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))))
  **  ((( &( "j" ) )) # UInt64  |-> (i + gap ))
  **  ((( &( "base" ) )) # Ptr  |-> slot_base)
  **  ((( &( "size" ) )) # UInt64  |-> slot_size)
  **  ((( &( "nmemb" ) )) # UInt64  |-> slot_count)
  **  ((( &( "gap" ) )) # UInt64  |-> gap)
  **  ((( &( "swapped" ) )) # Int  |-> swapped)
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
  “ (qsort_slot_address base nmemb size (base + (((i + gap ) * size ) * sizeof(UCHAR))) ) ”
.

Definition qsort_partial_solve_wit_5_aux :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z)  (PreH1 : ((@qsort_at A) values i a )) (PreH2 : ((@qsort_at A) values (i + gap ) b )) (PreH3 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH4 : (i < (slot_count - gap ))) (PreH5 : (slot_base = base)) (PreH6 : (bytes = slot_base)) (PreH7 : (slot_size = size)) (PreH8 : (slot_count = nmemb)) (PreH9 : ((@qsort_total_preorder A) le )) (PreH10 : (1 <= gap)) (PreH11 : (gap <= slot_count)) (PreH12 : (0 < slot_size)) (PreH13 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH14 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= (slot_count - gap ))) (PreH17 : (((@Zlength A) (values)) = slot_count)) (PreH18 : ((@Permutation A) original values )) (PreH19 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
(  “ (qsort_slot_address slot_base slot_count slot_size (bytes + ((i * slot_size ) * sizeof(UCHAR))) ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) ) ”
  &&  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values (i + gap ) b ) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
.

Definition qsort_partial_solve_wit_5 := qsort_partial_solve_wit_5_pure -> qsort_partial_solve_wit_5_aux.

Definition qsort_partial_solve_wit_6 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
(  “ (retval > 0) ”
  &&  “ ((@qsort_comparison A) le a b retval ) ”
  &&  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values (i + gap ) b ) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
.

Definition qsort_partial_solve_wit_7 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
(  “ (0 <= i) ”
  &&  “ (i < (i + gap )) ”
  &&  “ ((i + gap ) < ((@Zlength A) (values))) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (retval > 0) ”
  &&  “ ((@qsort_comparison A) le a b retval ) ”
  &&  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values (i + gap ) b ) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size a )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
.

Definition qsort_partial_solve_wit_8 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (original: (@list A)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) (slot_base: Z) (slot_count: Z) (slot_size: Z) (values: (@list A)) (current_rows: (@list (@list Z))) (a: A) (b: A) (bytes: Z) (gap: Z) (i: Z) (swapped: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((@qsort_comparison A) le a b retval )) (PreH3 : ((@qsort_at A) values i a )) (PreH4 : ((@qsort_at A) values (i + gap ) b )) (PreH5 : (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values)))) (PreH6 : (i < (slot_count - gap ))) (PreH7 : (slot_base = base)) (PreH8 : (bytes = slot_base)) (PreH9 : (slot_size = size)) (PreH10 : (slot_count = nmemb)) (PreH11 : ((@qsort_total_preorder A) le )) (PreH12 : (1 <= gap)) (PreH13 : (gap <= slot_count)) (PreH14 : (0 < slot_size)) (PreH15 : (slot_count <= (UINT64_MAX ÷ 10 ))) (PreH16 : ((slot_count * slot_size ) <= UINT64_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= (slot_count - gap ))) (PreH19 : (((@Zlength A) (values)) = slot_count)) (PreH20 : ((@Permutation A) original values )) (PreH21 : (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i ))),
(  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
  **  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
|--
(  “ (0 <= i) ”
  &&  “ (i < (i + gap )) ”
  &&  “ ((i + gap ) < ((@Zlength A) (values))) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (retval <= 0) ”
  &&  “ ((@qsort_comparison A) le a b retval ) ”
  &&  “ ((@qsort_at A) values i a ) ”
  &&  “ ((@qsort_at A) values (i + gap ) b ) ”
  &&  “ (((@Zlength (@list Z)) (current_rows)) = ((@Zlength A) (values))) ”
  &&  “ (i < (slot_count - gap )) ”
  &&  “ (slot_base = base) ”
  &&  “ (bytes = slot_base) ”
  &&  “ (slot_size = size) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= slot_count) ”
  &&  “ (0 < slot_size) ”
  &&  “ (slot_count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((slot_count * slot_size ) <= UINT64_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (slot_count - gap )) ”
  &&  “ (((@Zlength A) (values)) = slot_count) ”
  &&  “ ((@Permutation A) original values ) ”
  &&  “ (((gap = 1) /\ (swapped = 0)) -> ((@qsort_prefix_ordered A) le values i )) ”
  &&  (UCharArray2.missing bytes ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) 0 ((@Zlength A) (values)) slot_size current_rows )
  **  ((@qsort_reprs_missing A) repr ((@cons Z) (i) (((@cons Z) ((i + gap )) ((@nil Z))))) values current_rows )
  **  ((@qsort_element_at A) repr (bytes + ((i * slot_size ) * sizeof(UCHAR))) slot_size a )
  **  ((@qsort_element_at A) repr (bytes + (((i + gap ) * slot_size ) * sizeof(UCHAR))) slot_size b )
&&
((func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval_2 =>
  (“ ((@qsort_comparison A) le x y retval_2 ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F))
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar))))
.

Definition qsort_which_implies_wit_1 :=
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))
|--
  EX (slot_base: Z)  (slot_count: Z)  (slot_size: Z) ,
(  “ (slot_base = base) ”
  &&  “ (slot_count = nmemb) ”
  &&  “ (slot_size = size) ”
  &&  emp
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
.

Definition qsort_which_implies_wit_2 :=
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (slot_base: Z) (slot_count: Z) (slot_size: Z) (a: A) (b: A) (compar: Z) ,
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  TT && emp 
&&
(func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F)))
) \/
(
forall (A: Type) (repr: ((@list Z) -> (A -> Assertion))) (le: (A -> (A -> Prop))) (slot_base: Z) (slot_count: Z) (slot_size: Z) (a: A) (b: A) (compar: Z) ,
(  TT && emp 
&&
((@qsort_cmp_spec A) (repr) (le) (slot_base) (slot_count) (slot_size) (compar)))
|--
(  TT && emp 
&&
(func_ptr_spec compar (fun F =>
ALL (x: A),
ALL (y: A),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  (“ (qsort_slot_address slot_base slot_count slot_size p ) ”
  &&  “ (qsort_slot_address slot_base slot_count slot_size q ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ ((@qsort_comparison A) le x y retval ) ”
  &&  ((@qsort_element_at A) repr p slot_size x )
  **  ((@qsort_element_at A) repr q slot_size y )))
  F)))
).

(* Shallow FunAssertion specs for qsort. *)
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

Definition qsort_default_entail_pure_bytes :=
forall (A: Type) (repr: ((@list Z) -> (A -> Prop))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar))))
|--
EX (A_2: Type) (repr_2: ((@list Z) -> (A_2 -> Assertion))) (le_2: (A_2 -> (A_2 -> Prop))) (original_2: (@list A_2)) (rows_2: (@list (@list Z))) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A_2) (original_2))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A_2) le_2 ) ”
  &&  (UCharArray2.full base nmemb size rows_2 )
  **  ((@qsort_reprs A_2) repr_2 original_2 rows_2 )
&&
((@qsort_cmp_spec A_2) (repr_2) (le_2) (base) (nmemb) (size) (compar))))
  **
  (  (EX (result_2: (@list A_2))  (sorted_rows_2: (@list (@list Z))) ,
  “ ((@Permutation A_2) original_2 result_2 ) ”
  &&  “ ((@Sorted A_2) le_2 result_2 ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows_2 )
  **  ((@qsort_reprs A_2) repr_2 result_2 sorted_rows_2 ))
  -*
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
.

Module Type VC_Correct.


Axiom proof_of_memswap_safety_wit_1 : memswap_safety_wit_1.
Axiom proof_of_memswap_entail_wit_1 : memswap_entail_wit_1.
Axiom proof_of_memswap_entail_wit_2 : memswap_entail_wit_2.
Axiom proof_of_memswap_return_wit_1 : memswap_return_wit_1.
Axiom proof_of_memswap_partial_solve_wit_1 : memswap_partial_solve_wit_1.
Axiom proof_of_memswap_partial_solve_wit_2 : memswap_partial_solve_wit_2.
Axiom proof_of_memswap_partial_solve_wit_3 : memswap_partial_solve_wit_3.
Axiom proof_of_memswap_partial_solve_wit_4 : memswap_partial_solve_wit_4.
Axiom proof_of_newgap_safety_wit_1 : newgap_safety_wit_1.
Axiom proof_of_newgap_safety_wit_2 : newgap_safety_wit_2.
Axiom proof_of_newgap_safety_wit_3 : newgap_safety_wit_3.
Axiom proof_of_newgap_safety_wit_4 : newgap_safety_wit_4.
Axiom proof_of_newgap_safety_wit_5 : newgap_safety_wit_5.
Axiom proof_of_newgap_safety_wit_6 : newgap_safety_wit_6.
Axiom proof_of_newgap_safety_wit_7 : newgap_safety_wit_7.
Axiom proof_of_newgap_safety_wit_8 : newgap_safety_wit_8.
Axiom proof_of_newgap_safety_wit_9 : newgap_safety_wit_9.
Axiom proof_of_newgap_safety_wit_10 : newgap_safety_wit_10.
Axiom proof_of_newgap_safety_wit_11 : newgap_safety_wit_11.
Axiom proof_of_newgap_return_wit_1 : newgap_return_wit_1.
Axiom proof_of_newgap_return_wit_2 : newgap_return_wit_2.
Axiom proof_of_newgap_return_wit_3 : newgap_return_wit_3.
Axiom proof_of_newgap_return_wit_4 : newgap_return_wit_4.
Axiom proof_of_qsort_open_pair_return_wit_1 : qsort_open_pair_return_wit_1.
Axiom proof_of_qsort_close_pair_return_wit_1 : qsort_close_pair_return_wit_1.
Axiom proof_of_qsort_swap_elements_return_wit_1 : qsort_swap_elements_return_wit_1.
Axiom proof_of_qsort_swap_elements_partial_solve_wit_1 : qsort_swap_elements_partial_solve_wit_1.
Axiom proof_of_qsort_swap_elements_partial_solve_wit_2 : qsort_swap_elements_partial_solve_wit_2.
Axiom proof_of_qsort_swap_elements_which_implies_wit_1 : qsort_swap_elements_which_implies_wit_1.
Axiom proof_of_qsort_safety_wit_1 : qsort_safety_wit_1.
Axiom proof_of_qsort_safety_wit_2 : qsort_safety_wit_2.
Axiom proof_of_qsort_safety_wit_3 : qsort_safety_wit_3.
Axiom proof_of_qsort_safety_wit_4 : qsort_safety_wit_4.
Axiom proof_of_qsort_safety_wit_5 : qsort_safety_wit_5.
Axiom proof_of_qsort_safety_wit_6 : qsort_safety_wit_6.
Axiom proof_of_qsort_safety_wit_7 : qsort_safety_wit_7.
Axiom proof_of_qsort_safety_wit_8 : qsort_safety_wit_8.
Axiom proof_of_qsort_entail_wit_1 : qsort_entail_wit_1.
Axiom proof_of_qsort_entail_wit_2_1 : qsort_entail_wit_2_1.
Axiom proof_of_qsort_entail_wit_2_2 : qsort_entail_wit_2_2.
Axiom proof_of_qsort_entail_wit_3 : qsort_entail_wit_3.
Axiom proof_of_qsort_entail_wit_4_1 : qsort_entail_wit_4_1.
Axiom proof_of_qsort_entail_wit_4_2 : qsort_entail_wit_4_2.
Axiom proof_of_qsort_entail_wit_5_1 : qsort_entail_wit_5_1.
Axiom proof_of_qsort_entail_wit_5_2 : qsort_entail_wit_5_2.
Axiom proof_of_qsort_return_wit_1 : qsort_return_wit_1.
Axiom proof_of_qsort_return_wit_2 : qsort_return_wit_2.
Axiom proof_of_qsort_partial_solve_wit_1 : qsort_partial_solve_wit_1.
Axiom proof_of_qsort_partial_solve_wit_2 : qsort_partial_solve_wit_2.
Axiom proof_of_qsort_partial_solve_wit_3 : qsort_partial_solve_wit_3.
Axiom proof_of_qsort_partial_solve_wit_4 : qsort_partial_solve_wit_4.
Axiom proof_of_qsort_partial_solve_wit_5_pure : qsort_partial_solve_wit_5_pure.
Axiom proof_of_qsort_partial_solve_wit_5 : qsort_partial_solve_wit_5.
Axiom proof_of_qsort_partial_solve_wit_6 : qsort_partial_solve_wit_6.
Axiom proof_of_qsort_partial_solve_wit_7 : qsort_partial_solve_wit_7.
Axiom proof_of_qsort_partial_solve_wit_8 : qsort_partial_solve_wit_8.
Axiom proof_of_qsort_which_implies_wit_1 : qsort_which_implies_wit_1.
Axiom proof_of_qsort_which_implies_wit_2 : qsort_which_implies_wit_2.
Axiom proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.

End VC_Correct.
