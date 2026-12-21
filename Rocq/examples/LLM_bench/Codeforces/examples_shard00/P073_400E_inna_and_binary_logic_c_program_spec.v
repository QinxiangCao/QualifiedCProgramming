From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P073_400E_inna_and_binary_logic_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib.
Module Export ProgramPredicates := P073_400E_inna_and_binary_logic_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32;  * i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (initial_a: (@list Z)),
ALL (updates: (@list (Z * Z))),
ALL (positions_data: (@list Z)),
ALL (values_data: (@list Z)),
HoareFun ([i32;  * i32; i32;  * i32;  * i32;  * i64], void)%ctype
  (fun '((_ as size), ((_ as input), ((_ as m), ((_ as positions), ((_ as values), (_ as out)))))) =>
  (“ (1 <= ((@Zlength Z) (initial_a))) ”
  &&  “ (((@Zlength Z) (initial_a)) <= 100000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (updates))) ”
  &&  “ (((@Zlength (Z * Z)) (updates)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (initial_a)))) -> ((0 <= (Znth i initial_a 0)) /\ ((Znth i initial_a 0) <= 100000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (updates)))) -> (((0 <= ((@fst Z Z) ((Znth i updates inhabitant)))) /\ (((@fst Z Z) ((Znth i updates inhabitant))) < ((@Zlength Z) (initial_a)))) /\ ((0 <= ((@snd Z Z) ((Znth i updates inhabitant)))) /\ (((@snd Z Z) ((Znth i updates inhabitant))) <= 100000)))) ”
  &&  “ (size = ((@Zlength Z) (initial_a))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (updates))) ”
  &&  “ (((@Zlength Z) (positions_data)) = m) ”
  &&  “ (((@Zlength Z) (values_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((@fst Z Z) ((Znth i updates inhabitant))) = (Znth i positions_data 0)) /\ (((@snd Z Z) ((Znth i updates inhabitant))) = (Znth i values_data 0)))) ”
  &&  (IntArray.full input size initial_a )
  **  (IntArray.full positions m positions_data )
  **  (IntArray.full values m values_data )
  **  (Int64Array.undef_full out m )
  **  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "pref" ) )) # Ptr  |->_)
  **  ((( &( "suff" ) )) # Ptr  |->_)
  **  ((( &( "cnt" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Ptr  |->_)))
  (fun '((_ as size), ((_ as input), ((_ as m), ((_ as positions), ((_ as values), (_ as out)))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec initial_a updates result ) ”
  &&  (IntArray.full input size initial_a )
  **  (IntArray.full positions m positions_data )
  **  (IntArray.full values m values_data )
  **  (Int64Array.full out m result )
  **  ((( &( "n" ) )) # Int  |-> size)
  **  ((( &( "pref" ) )) # Ptr  |-> 0)
  **  ((( &( "suff" ) )) # Ptr  |-> 0)
  **  ((( &( "cnt" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Ptr  |-> 0)))
  F.
End WithCEnv.
End solver.
Module update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (N: Z),
ALL (PP: Z),
ALL (SP: Z),
ALL (CP: Z),
ALL (LP: Z),
ALL (xs: (@list Z)),
ALL (pr: (@list Z)),
ALL (su: (@list Z)),
ALL (ct: (@list Z)),
ALL (ln: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as v), ((_ as l), ((_ as r), ((_ as p), (_ as x))))) =>
  (“ (1 <= N) ”
  &&  “ (N <= 100000) ”
  &&  “ (1 <= v) ”
  &&  “ (v < (4 * N )) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= p) ”
  &&  “ (p < r) ”
  &&  “ (r <= N) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (((@Zlength Z) (xs)) = N) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < N)) -> ((0 <= (Znth k xs 0)) /\ ((Znth k xs 0) <= 100000))) ”
  &&  “ (P073Layout N v l r ) ”
  &&  “ (P073Tree N v l r xs pr su ct ln ) ”
  &&  “ (P073BufferBounds N pr su ct ln ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full PP (68 * N ) pr )
  **  (IntArray.full SP (68 * N ) su )
  **  (Int64Array.full CP (68 * N ) ct )
  **  (IntArray.full LP (4 * N ) ln )))
  (fun '((_ as v), ((_ as l), ((_ as r), ((_ as p), (_ as x))))) (_ : unit) =>
  (EX (pr1: (@list Z))  (su1: (@list Z))  (ct1: (@list Z)) ,
  “ (P073Tree N v l r ((@replace_Znth Z) (p) (x) (xs)) pr1 su1 ct1 ln ) ”
  &&  “ (P073OutsideTree N v l r pr su ct ln pr1 su1 ct1 ln ) ”
  &&  “ (P073BufferBounds N pr1 su1 ct1 ln ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full PP (68 * N ) pr1 )
  **  (IntArray.full SP (68 * N ) su1 )
  **  (Int64Array.full CP (68 * N ) ct1 )
  **  (IntArray.full LP (4 * N ) ln )))
  F.
End WithCEnv.
End update.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (N: Z),
ALL (PP: Z),
ALL (SP: Z),
ALL (CP: Z),
ALL (LP: Z),
ALL (xs: (@list Z)),
ALL (pr: (@list Z)),
ALL (su: (@list Z)),
ALL (ct: (@list Z)),
ALL (ln: (@list Z)),
HoareFun ([i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as v), ((_ as l), ((_ as r), (_ as a)))) =>
  (“ (1 <= N) ”
  &&  “ (N <= 100000) ”
  &&  “ (1 <= v) ”
  &&  “ (v < (4 * N )) ”
  &&  “ (0 <= l) ”
  &&  “ (l < r) ”
  &&  “ (r <= N) ”
  &&  “ (((@Zlength Z) (xs)) = N) ”
  &&  “ (((@Zlength Z) (ln)) = (4 * N )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < N)) -> ((0 <= (Znth k xs 0)) /\ ((Znth k xs 0) <= 100000))) ”
  &&  “ (P073Layout N v l r ) ”
  &&  “ (P073ZeroTree N v l r pr su ct ln ) ”
  &&  “ (P073BufferBounds N pr su ct ln ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full a N xs )
  **  (IntArray.full PP (68 * N ) pr )
  **  (IntArray.full SP (68 * N ) su )
  **  (Int64Array.full CP (68 * N ) ct )
  **  (IntArray.full LP (4 * N ) ln )))
  (fun '((_ as v), ((_ as l), ((_ as r), (_ as a)))) (_ : unit) =>
  (EX (pr1: (@list Z))  (su1: (@list Z))  (ct1: (@list Z))  (ln1: (@list Z)) ,
  “ (P073Tree N v l r xs pr1 su1 ct1 ln1 ) ”
  &&  “ (P073OutsideTree N v l r pr su ct ln pr1 su1 ct1 ln1 ) ”
  &&  “ (P073BufferBounds N pr1 su1 ct1 ln1 ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full a N xs )
  **  (IntArray.full PP (68 * N ) pr1 )
  **  (IntArray.full SP (68 * N ) su1 )
  **  (Int64Array.full CP (68 * N ) ct1 )
  **  (IntArray.full LP (4 * N ) ln1 )))
  F.
End WithCEnv.
End build.
Module pull.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
ALL (N: Z),
ALL (PP: Z),
ALL (SP: Z),
ALL (CP: Z),
ALL (LP: Z),
ALL (pr: (@list Z)),
ALL (su: (@list Z)),
ALL (ct: (@list Z)),
ALL (ln: (@list Z)),
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([i32], void)%ctype
  (fun v =>
  (“ (1 <= N) ”
  &&  “ (N <= 100000) ”
  &&  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < (4 * N )) ”
  &&  “ (0 < ((@Zlength Z) (xs))) ”
  &&  “ (0 < ((@Zlength Z) (ys))) ”
  &&  “ ((((@Zlength Z) (xs)) + ((@Zlength Z) (ys)) ) <= N) ”
  &&  “ (((@Znth Z) (v) (ln) (0)) = (((@Zlength Z) (xs)) + ((@Zlength Z) (ys)) )) ”
  &&  “ (((@Znth Z) ((2 * v )) (ln) (0)) = ((@Zlength Z) (xs))) ”
  &&  “ (((@Znth Z) (((2 * v ) + 1 )) (ln) (0)) = ((@Zlength Z) (ys))) ”
  &&  “ (P073NodePrefix N (2 * v ) 17 xs pr su ct ) ”
  &&  “ (P073NodePrefix N ((2 * v ) + 1 ) 17 ys pr su ct ) ”
  &&  “ (P073BufferBounds N pr su ct ln ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full PP (68 * N ) pr )
  **  (IntArray.full SP (68 * N ) su )
  **  (Int64Array.full CP (68 * N ) ct )
  **  (IntArray.full LP (4 * N ) ln )))
  (fun v (_ : unit) =>
  (EX (pr1: (@list Z))  (su1: (@list Z))  (ct1: (@list Z)) ,
  “ (P073NodePrefix N v 17 ((@app Z) (xs) (ys)) pr1 su1 ct1 ) ”
  &&  “ (P073NodeFrame N v 17 pr su ct pr1 su1 ct1 ) ”
  &&  “ (P073BufferBounds N pr1 su1 ct1 ln ) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "pref" ) )) # Ptr  |-> PP)
  **  ((( &( "suff" ) )) # Ptr  |-> SP)
  **  ((( &( "cnt" ) )) # Ptr  |-> CP)
  **  ((( &( "len" ) )) # Ptr  |-> LP)
  **  (IntArray.full PP (68 * N ) pr1 )
  **  (IntArray.full SP (68 * N ) su1 )
  **  (Int64Array.full CP (68 * N ) ct1 )
  **  (IntArray.full LP (4 * N ) ln )))
  F.
End WithCEnv.
End pull.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (contents: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  ((IntArray.full ptr cap contents )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_int64 : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (contents: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  ((Int64Array.full ptr cap contents )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as count), (_ as size)) =>
  (“ (0 < count) ”
  &&  “ ((count * size ) <= INT_MAX) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as count), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval count ((@repeat_Z Z) (0) (count)) )))
  F.
Definition calloc_int64 : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as count), (_ as size)) =>
  (“ (0 < count) ”
  &&  “ ((count * size ) <= INT_MAX) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as count), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval count ((@repeat_Z Z) (0) (count)) )))
  F.
End WithCEnv.
End calloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 < cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  “ (size <= INT_MAX) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "update" ) ) Specs.update.default.
End WithCEnv.
End update.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End WithCEnv.
End build.
Module pull.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pull" ) ) Specs.pull.default.
End WithCEnv.
End pull.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End WithCEnv.
End calloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.default.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
