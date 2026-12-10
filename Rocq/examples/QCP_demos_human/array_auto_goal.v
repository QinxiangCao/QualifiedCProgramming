From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_shape_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_strategy_proof.

Module Specs.
Module array_to_list.
Definition default : naive_C_Rules.Spec ([ * i32; i32],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * i32; i32],  * struct "list")%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )))
  (fun '((_ as a), (_ as n)) retval =>
  ((listrep retval )
  **  (IntArray.full_shape a n )))
  F.
End array_to_list.
Module malloc_list.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> data0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)))
  F.
End malloc_list.
Module memset.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as value))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as value))) (_ : unit) =>
  ((IntArray.full_shape a n )))
  F.
End memset.
Module array_max.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )))
  (fun '((_ as a), (_ as n)) retval =>
  ((IntArray.full_shape a n )))
  F.
End array_max.
Module pointwise_mul.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full c n )))
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) (_ : unit) =>
  ((UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape c n )))
  F.
End pointwise_mul.
Module array_vector_sum.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full ret n )))
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) (_ : unit) =>
  ((UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape ret n )))
  F.
End array_vector_sum.
Module array_swap.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )))
  (fun '((_ as a), ((_ as b), (_ as n))) (_ : unit) =>
  ((IntArray.full_shape a n )
  **  (IntArray.full_shape b n )))
  F.
End array_swap.
Module array_concat.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.undef_full ret (n + m ) )))
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) (_ : unit) =>
  ((IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.full_shape ret (n + m ) )))
  F.
End array_concat.
Module array_copy1.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full dest n )
  **  (IntArray.full_shape src n )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((IntArray.full_shape dest n )
  **  (IntArray.full_shape src n )))
  F.
End array_copy1.
Module arr_sum.
Definition default : naive_C_Rules.Spec ([i32;  * u32], u32)%ctype :=
  fun F =>
HoareFun ([i32;  * u32], u32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )))
  (fun '((_ as n), (_ as a)) retval =>
  ((UIntArray.full_shape a n )))
  F.
End arr_sum.
End Specs.

Module FnPtrSpec.
Module array_to_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_to_list" ) ) Specs.array_to_list.default.
End array_to_list.
Module malloc_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list" ) ) Specs.malloc_list.default.
End malloc_list.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
Module array_max.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_max" ) ) Specs.array_max.default.
End array_max.
Module pointwise_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "pointwise_mul" ) ) Specs.pointwise_mul.default.
End pointwise_mul.
Module array_vector_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_vector_sum" ) ) Specs.array_vector_sum.default.
End array_vector_sum.
Module array_swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_swap" ) ) Specs.array_swap.default.
End array_swap.
Module array_concat.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_concat" ) ) Specs.array_concat.default.
End array_concat.
Module array_copy1.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_copy1" ) ) Specs.array_copy1.default.
End array_copy1.
Module arr_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum" ) ) Specs.arr_sum.default.
End arr_sum.
End FnPtrSpec.

(*----- Function arr_sum -----*)

Definition arr_sum_safety_wit_1 :=
forall (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "ret" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.full_shape a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_2 :=
forall (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "ret" ) )) # UInt  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.full_shape a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_3 :=
forall (n: Z) (a: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  ((( &( "ret" ) )) # UInt  |-> (unsigned_last_nbits ((v + x )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_safety_wit_4 :=
forall (n: Z) (a: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  ((( &( "ret" ) )) # UInt  |-> (unsigned_last_nbits ((v + x )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_entail_wit_1 :=
forall (n: Z) (a: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
.

Definition arr_sum_entail_wit_2 :=
forall (n: Z) (a: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
.

Definition arr_sum_return_wit_1 :=
forall (n: Z) (a: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
|--
  (UIntArray.full_shape a n )
.

Definition arr_sum_partial_solve_wit_1 :=
forall (n: Z) (a: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.missing_i_shape a i 0 n )
.

(*----- Function array_copy1 -----*)

Definition array_copy1_safety_wit_1 :=
forall (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_full dest n )
  **  (IntArray.full_shape src n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_copy1_safety_wit_2 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape dest 0 (i + 1 ) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full_shape src n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_copy1_safety_wit_3 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape dest 0 (i + 1 ) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full_shape src n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_copy1_entail_wit_1 :=
forall (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.undef_full dest n )
  **  (IntArray.full_shape src n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg_shape dest 0 0 )
  **  (IntArray.undef_seg dest 0 n )
  **  (IntArray.full_shape src n )
.

Definition array_copy1_entail_wit_2 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape dest 0 (i + 1 ) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full_shape src n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg_shape dest 0 (i + 1 ) )
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full_shape src n )
.

Definition array_copy1_return_wit_1 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape dest 0 i )
  **  (IntArray.undef_seg dest i n )
  **  (IntArray.full_shape src n )
|--
  (IntArray.full_shape dest n )
  **  (IntArray.full_shape src n )
.

Definition array_copy1_partial_solve_wit_1 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape dest 0 i )
  **  (IntArray.undef_seg dest i n )
  **  (IntArray.full_shape src n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((src + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape src i 0 n )
  **  (IntArray.seg_shape dest 0 i )
  **  (IntArray.undef_seg dest i n )
.

Definition array_copy1_partial_solve_wit_2 :=
forall (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape src n )
  **  (IntArray.seg_shape dest 0 i )
  **  (IntArray.undef_seg dest i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((dest + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg dest (i + 1 ) n )
  **  (IntArray.full_shape src n )
  **  (IntArray.seg_shape dest 0 i )
.

(*----- Function array_concat -----*)

Definition array_concat_safety_wit_1 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.undef_full ret (n + m ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_concat_safety_wit_2 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 (i + 1 ) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape b m )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_concat_safety_wit_3 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 (i + 1 ) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape b m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_concat_safety_wit_4 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg_shape ret 0 i )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_concat_safety_wit_5 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.undef_seg ret (n + i_2 ) (n + m ) )
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  “ ((n + i_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + i_2 )) ”
.

Definition array_concat_safety_wit_6 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 ((n + i_2 ) + 1 ) )
  **  (IntArray.undef_seg ret ((n + i_2 ) + 1 ) (n + m ) )
  **  (IntArray.full_shape b m )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape a n )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition array_concat_safety_wit_7 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 ((n + i_2 ) + 1 ) )
  **  (IntArray.undef_seg ret ((n + i_2 ) + 1 ) (n + m ) )
  **  (IntArray.full_shape b m )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full_shape a n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_concat_entail_wit_1 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : ((n + m ) < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.undef_full ret (n + m ) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg_shape ret 0 0 )
  **  (IntArray.undef_seg ret 0 (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
.

Definition array_concat_entail_wit_2 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 (i + 1 ) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg_shape ret 0 (i + 1 ) )
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
.

Definition array_concat_entail_wit_3 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 i )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg_shape ret 0 (n + 0 ) )
  **  (IntArray.undef_seg ret (n + 0 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
.

Definition array_concat_entail_wit_4 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 ((n + i_2 ) + 1 ) )
  **  (IntArray.undef_seg ret ((n + i_2 ) + 1 ) (n + m ) )
  **  (IntArray.full_shape b m )
  **  (IntArray.full_shape a n )
|--
  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= m) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.seg_shape ret 0 (n + (i_2 + 1 ) ) )
  **  (IntArray.undef_seg ret (n + (i_2 + 1 ) ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
.

Definition array_concat_return_wit_1 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 >= m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.undef_seg ret (n + i_2 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.full_shape ret (n + m ) )
.

Definition array_concat_partial_solve_wit_1 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 i )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape a i 0 n )
  **  (IntArray.seg_shape ret 0 i )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full_shape b m )
.

Definition array_concat_partial_solve_wit_2 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : ((n + m ) < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.seg_shape ret 0 i )
  **  (IntArray.undef_seg ret i (n + m ) )
  **  (IntArray.full_shape b m )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((ret + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ret (i + 1 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.seg_shape ret 0 i )
  **  (IntArray.full_shape b m )
.

Definition array_concat_partial_solve_wit_3 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.undef_seg ret (n + i_2 ) (n + m ) )
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
|--
  EX (x: Z) ,
  “ (i_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= m) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((b + (i_2 * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape b i_2 0 m )
  **  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.undef_seg ret (n + i_2 ) (n + m ) )
  **  (IntArray.full_shape a n )
.

Definition array_concat_partial_solve_wit_4 :=
forall (ret: Z) (a: Z) (n: Z) (b: Z) (m: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < m)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (0 <= m)) (PreH9 : ((n + m ) < INT_MAX)),
  (IntArray.full_shape b m )
  **  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.undef_seg ret (n + i_2 ) (n + m ) )
  **  (IntArray.full_shape a n )
|--
  “ (i_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= m) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (((ret + ((n + i_2 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ret ((n + i_2 ) + 1 ) (n + m ) )
  **  (IntArray.full_shape b m )
  **  (IntArray.seg_shape ret 0 (n + i_2 ) )
  **  (IntArray.full_shape a n )
.

(*----- Function array_swap -----*)

Definition array_swap_safety_wit_1 :=
forall (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_swap_safety_wit_2 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape b n )
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_swap_safety_wit_3 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape b n )
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_swap_entail_wit_1 :=
forall (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
.

Definition array_swap_entail_wit_2 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape b n )
  **  (IntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
.

Definition array_swap_return_wit_1 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
.

Definition array_swap_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape a i 0 n )
  **  (IntArray.full_shape b n )
.

Definition array_swap_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape b i 0 n )
  **  (IntArray.full_shape a n )
.

Definition array_swap_partial_solve_wit_3 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape b n )
  **  (IntArray.full_shape a n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i_shape a i 0 n )
  **  (IntArray.full_shape b n )
.

Definition array_swap_partial_solve_wit_4 :=
forall (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i_shape b i 0 n )
  **  (IntArray.full_shape a n )
.

(*----- Function array_vector_sum -----*)

Definition array_vector_sum_safety_wit_1 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full ret n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_vector_sum_safety_wit_2 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape ret 0 (i + 1 ) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_vector_sum_safety_wit_3 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape ret 0 (i + 1 ) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Ptr  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_vector_sum_entail_wit_1 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full ret n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.seg_shape ret 0 0 )
  **  (UIntArray.undef_seg ret 0 n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
.

Definition array_vector_sum_entail_wit_2 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape ret 0 (i + 1 ) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.seg_shape ret 0 (i + 1 ) )
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
.

Definition array_vector_sum_return_wit_1 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
|--
  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape ret n )
.

Definition array_vector_sum_partial_solve_wit_1 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.missing_i_shape a i 0 n )
  **  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full_shape b n )
.

Definition array_vector_sum_partial_solve_wit_2 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
  **  (UIntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.missing_i_shape b i 0 n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
.

Definition array_vector_sum_partial_solve_wit_3 :=
forall (ret: Z) (a: Z) (b: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape ret 0 i )
  **  (UIntArray.undef_seg ret i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((ret + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg ret (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape ret 0 i )
.

(*----- Function pointwise_mul -----*)

Definition pointwise_mul_safety_wit_1 :=
forall (a: Z) (b: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full c n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pointwise_mul_safety_wit_2 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape c 0 (i + 1 ) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition pointwise_mul_safety_wit_3 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape c 0 (i + 1 ) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pointwise_mul_entail_wit_1 :=
forall (a: Z) (b: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full c n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.seg_shape c 0 0 )
  **  (UIntArray.undef_seg c 0 n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
.

Definition pointwise_mul_entail_wit_2 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape c 0 (i + 1 ) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.seg_shape c 0 (i + 1 ) )
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
.

Definition pointwise_mul_return_wit_1 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
|--
  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape c n )
.

Definition pointwise_mul_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.missing_i_shape a i 0 n )
  **  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full_shape b n )
.

Definition pointwise_mul_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
  **  (UIntArray.full_shape b n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.missing_i_shape b i 0 n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
.

Definition pointwise_mul_partial_solve_wit_3 :=
forall (a: Z) (b: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape c 0 i )
  **  (UIntArray.undef_seg c i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((c + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg c (i + 1 ) n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape a n )
  **  (UIntArray.seg_shape c 0 i )
.

(*----- Function array_max -----*)

Definition array_max_safety_wit_1 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition array_max_safety_wit_2 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_safety_wit_3 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_max_safety_wit_4 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z) (x_2: Z)  (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  ((( &( "max" ) )) # Int  |-> x_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_max_safety_wit_5 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z) (x_2: Z)  (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  ((( &( "max" ) )) # Int  |-> x_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_safety_wit_6 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  ((( &( "max" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_max_safety_wit_7 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  ((( &( "max" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_max_entail_wit_1 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
.

Definition array_max_entail_wit_2_1 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
.

Definition array_max_entail_wit_2_2 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
.

Definition array_max_return_wit_1 :=
forall (a: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  (IntArray.full_shape a n )
.

Definition array_max_partial_solve_wit_1 :=
forall (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape a i 0 n )
.

Definition array_max_partial_solve_wit_2 :=
forall (a: Z) (n: Z) (v: Z) (i: Z) (x: Z)  (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  EX (x_2: Z) ,
  “ (x > v) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> x_2)
  **  (IntArray.missing_i_shape a i 0 n )
.

(*----- Function memset -----*)

Definition memset_safety_wit_1 :=
forall (a: Z) (n: Z) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.undef_full a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memset_safety_wit_2 :=
forall (a: Z) (n: Z) (value: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape a 0 (i + 1 ) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memset_safety_wit_3 :=
forall (a: Z) (n: Z) (value: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape a 0 (i + 1 ) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memset_entail_wit_1 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.undef_full a n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg_shape a 0 0 )
  **  (IntArray.undef_seg a 0 n )
.

Definition memset_entail_wit_2 :=
forall (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape a 0 (i + 1 ) )
  **  (IntArray.undef_seg a (i + 1 ) n )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.seg_shape a 0 (i + 1 ) )
  **  (IntArray.undef_seg a (i + 1 ) n )
.

Definition memset_return_wit_1 :=
forall (a: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape a 0 i )
  **  (IntArray.undef_seg a i n )
|--
  (IntArray.full_shape a n )
.

Definition memset_partial_solve_wit_1 :=
forall (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)),
  (IntArray.seg_shape a 0 i )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.seg_shape a 0 i )
.

(*----- Function array_to_list -----*)

Definition array_to_list_safety_wit_1 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  ((( &( "head" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_to_list_safety_wit_2 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Ptr  |-> retval)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full_shape a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition array_to_list_safety_wit_3 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z) (x: Z) (retval_2: Z) (retval_next_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next_2 = 0)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (tail_next = 0)) (PreH9 : (retval <> 0)) (PreH10 : (retval_next = 0)) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)),
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next_2)
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "tail" ) )) # Ptr  |-> retval_2)
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval_2)
  **  (lseg head tail )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition array_to_list_safety_wit_4 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z) (x: Z) (retval_2: Z) (retval_next_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next_2 = 0)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (tail_next = 0)) (PreH9 : (retval <> 0)) (PreH10 : (retval_next = 0)) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)),
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next_2)
  **  (IntArray.full_shape a n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "tail" ) )) # Ptr  |-> retval_2)
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval_2)
  **  (lseg head tail )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition array_to_list_entail_wit_1 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  (IntArray.full_shape a n )
|--
  EX (v: Z)  (tail_next: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (tail_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg retval retval )
  **  (IntArray.full_shape a n )
.

Definition array_to_list_entail_wit_2 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z) (x: Z) (retval_2: Z) (retval_next_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next_2 = 0)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (head <> 0)) (PreH7 : (tail <> 0)) (PreH8 : (tail_next = 0)) (PreH9 : (retval <> 0)) (PreH10 : (retval_next = 0)) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)),
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next_2)
  **  (IntArray.full_shape a n )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> retval_2)
  **  (lseg head tail )
|--
  EX (v_2: Z)  (tail_next_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (tail_next_2 = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> tail_next_2)
  **  (lseg head retval_2 )
  **  (IntArray.full_shape a n )
.

Definition array_to_list_return_wit_1 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (tail_next = 0)) (PreH7 : (retval <> 0)) (PreH8 : (retval_next = 0)) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg head tail )
  **  (IntArray.full_shape a n )
|--
  (listrep head )
  **  (IntArray.full_shape a n )
.

Definition array_to_list_partial_solve_wit_1 :=
forall (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)),
  (IntArray.full_shape a n )
|--
  “ (0 = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
.

Definition array_to_list_partial_solve_wit_2 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (tail_next = 0)) (PreH7 : (retval <> 0)) (PreH8 : (retval_next = 0)) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)),
  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg head tail )
  **  (IntArray.full_shape a n )
|--
  EX (x: Z) ,
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (tail <> 0) ”
  &&  “ (tail_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape a i 0 n )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg head tail )
.

Definition array_to_list_partial_solve_wit_3 :=
forall (a: Z) (n: Z) (retval: Z) (retval_next: Z) (v: Z) (i: Z) (head: Z) (tail: Z) (tail_next: Z) (x: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (head <> 0)) (PreH5 : (tail <> 0)) (PreH6 : (tail_next = 0)) (PreH7 : (retval <> 0)) (PreH8 : (retval_next = 0)) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)),
  (IntArray.full_shape a n )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg head tail )
|--
  “ (x = x) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (head <> 0) ”
  &&  “ (tail <> 0) ”
  &&  “ (tail_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  ((&((tail)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail)  # "list" ->ₛ "next")) # Ptr  |-> tail_next)
  **  (lseg head tail )
.

Module Type VC_Correct.

Include sll_shape_Strategy_Correct.

Axiom proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1.
Axiom proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2.
Axiom proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3.
Axiom proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4.
Axiom proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1.
Axiom proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2.
Axiom proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1.
Axiom proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1.
Axiom proof_of_array_copy1_safety_wit_1 : array_copy1_safety_wit_1.
Axiom proof_of_array_copy1_safety_wit_2 : array_copy1_safety_wit_2.
Axiom proof_of_array_copy1_safety_wit_3 : array_copy1_safety_wit_3.
Axiom proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1.
Axiom proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2.
Axiom proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1.
Axiom proof_of_array_copy1_partial_solve_wit_1 : array_copy1_partial_solve_wit_1.
Axiom proof_of_array_copy1_partial_solve_wit_2 : array_copy1_partial_solve_wit_2.
Axiom proof_of_array_concat_safety_wit_1 : array_concat_safety_wit_1.
Axiom proof_of_array_concat_safety_wit_2 : array_concat_safety_wit_2.
Axiom proof_of_array_concat_safety_wit_3 : array_concat_safety_wit_3.
Axiom proof_of_array_concat_safety_wit_4 : array_concat_safety_wit_4.
Axiom proof_of_array_concat_safety_wit_5 : array_concat_safety_wit_5.
Axiom proof_of_array_concat_safety_wit_6 : array_concat_safety_wit_6.
Axiom proof_of_array_concat_safety_wit_7 : array_concat_safety_wit_7.
Axiom proof_of_array_concat_entail_wit_1 : array_concat_entail_wit_1.
Axiom proof_of_array_concat_entail_wit_2 : array_concat_entail_wit_2.
Axiom proof_of_array_concat_entail_wit_3 : array_concat_entail_wit_3.
Axiom proof_of_array_concat_entail_wit_4 : array_concat_entail_wit_4.
Axiom proof_of_array_concat_return_wit_1 : array_concat_return_wit_1.
Axiom proof_of_array_concat_partial_solve_wit_1 : array_concat_partial_solve_wit_1.
Axiom proof_of_array_concat_partial_solve_wit_2 : array_concat_partial_solve_wit_2.
Axiom proof_of_array_concat_partial_solve_wit_3 : array_concat_partial_solve_wit_3.
Axiom proof_of_array_concat_partial_solve_wit_4 : array_concat_partial_solve_wit_4.
Axiom proof_of_array_swap_safety_wit_1 : array_swap_safety_wit_1.
Axiom proof_of_array_swap_safety_wit_2 : array_swap_safety_wit_2.
Axiom proof_of_array_swap_safety_wit_3 : array_swap_safety_wit_3.
Axiom proof_of_array_swap_entail_wit_1 : array_swap_entail_wit_1.
Axiom proof_of_array_swap_entail_wit_2 : array_swap_entail_wit_2.
Axiom proof_of_array_swap_return_wit_1 : array_swap_return_wit_1.
Axiom proof_of_array_swap_partial_solve_wit_1 : array_swap_partial_solve_wit_1.
Axiom proof_of_array_swap_partial_solve_wit_2 : array_swap_partial_solve_wit_2.
Axiom proof_of_array_swap_partial_solve_wit_3 : array_swap_partial_solve_wit_3.
Axiom proof_of_array_swap_partial_solve_wit_4 : array_swap_partial_solve_wit_4.
Axiom proof_of_array_vector_sum_safety_wit_1 : array_vector_sum_safety_wit_1.
Axiom proof_of_array_vector_sum_safety_wit_2 : array_vector_sum_safety_wit_2.
Axiom proof_of_array_vector_sum_safety_wit_3 : array_vector_sum_safety_wit_3.
Axiom proof_of_array_vector_sum_entail_wit_1 : array_vector_sum_entail_wit_1.
Axiom proof_of_array_vector_sum_entail_wit_2 : array_vector_sum_entail_wit_2.
Axiom proof_of_array_vector_sum_return_wit_1 : array_vector_sum_return_wit_1.
Axiom proof_of_array_vector_sum_partial_solve_wit_1 : array_vector_sum_partial_solve_wit_1.
Axiom proof_of_array_vector_sum_partial_solve_wit_2 : array_vector_sum_partial_solve_wit_2.
Axiom proof_of_array_vector_sum_partial_solve_wit_3 : array_vector_sum_partial_solve_wit_3.
Axiom proof_of_pointwise_mul_safety_wit_1 : pointwise_mul_safety_wit_1.
Axiom proof_of_pointwise_mul_safety_wit_2 : pointwise_mul_safety_wit_2.
Axiom proof_of_pointwise_mul_safety_wit_3 : pointwise_mul_safety_wit_3.
Axiom proof_of_pointwise_mul_entail_wit_1 : pointwise_mul_entail_wit_1.
Axiom proof_of_pointwise_mul_entail_wit_2 : pointwise_mul_entail_wit_2.
Axiom proof_of_pointwise_mul_return_wit_1 : pointwise_mul_return_wit_1.
Axiom proof_of_pointwise_mul_partial_solve_wit_1 : pointwise_mul_partial_solve_wit_1.
Axiom proof_of_pointwise_mul_partial_solve_wit_2 : pointwise_mul_partial_solve_wit_2.
Axiom proof_of_pointwise_mul_partial_solve_wit_3 : pointwise_mul_partial_solve_wit_3.
Axiom proof_of_array_max_safety_wit_1 : array_max_safety_wit_1.
Axiom proof_of_array_max_safety_wit_2 : array_max_safety_wit_2.
Axiom proof_of_array_max_safety_wit_3 : array_max_safety_wit_3.
Axiom proof_of_array_max_safety_wit_4 : array_max_safety_wit_4.
Axiom proof_of_array_max_safety_wit_5 : array_max_safety_wit_5.
Axiom proof_of_array_max_safety_wit_6 : array_max_safety_wit_6.
Axiom proof_of_array_max_safety_wit_7 : array_max_safety_wit_7.
Axiom proof_of_array_max_entail_wit_1 : array_max_entail_wit_1.
Axiom proof_of_array_max_entail_wit_2_1 : array_max_entail_wit_2_1.
Axiom proof_of_array_max_entail_wit_2_2 : array_max_entail_wit_2_2.
Axiom proof_of_array_max_return_wit_1 : array_max_return_wit_1.
Axiom proof_of_array_max_partial_solve_wit_1 : array_max_partial_solve_wit_1.
Axiom proof_of_array_max_partial_solve_wit_2 : array_max_partial_solve_wit_2.
Axiom proof_of_memset_safety_wit_1 : memset_safety_wit_1.
Axiom proof_of_memset_safety_wit_2 : memset_safety_wit_2.
Axiom proof_of_memset_safety_wit_3 : memset_safety_wit_3.
Axiom proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Axiom proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Axiom proof_of_memset_return_wit_1 : memset_return_wit_1.
Axiom proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1.
Axiom proof_of_array_to_list_safety_wit_1 : array_to_list_safety_wit_1.
Axiom proof_of_array_to_list_safety_wit_2 : array_to_list_safety_wit_2.
Axiom proof_of_array_to_list_safety_wit_3 : array_to_list_safety_wit_3.
Axiom proof_of_array_to_list_safety_wit_4 : array_to_list_safety_wit_4.
Axiom proof_of_array_to_list_entail_wit_1 : array_to_list_entail_wit_1.
Axiom proof_of_array_to_list_entail_wit_2 : array_to_list_entail_wit_2.
Axiom proof_of_array_to_list_return_wit_1 : array_to_list_return_wit_1.
Axiom proof_of_array_to_list_partial_solve_wit_1 : array_to_list_partial_solve_wit_1.
Axiom proof_of_array_to_list_partial_solve_wit_2 : array_to_list_partial_solve_wit_2.
Axiom proof_of_array_to_list_partial_solve_wit_3 : array_to_list_partial_solve_wit_3.

End VC_Correct.
