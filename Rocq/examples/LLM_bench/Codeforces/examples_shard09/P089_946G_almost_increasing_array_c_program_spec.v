From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P089_946G_almost_increasing_array_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Module Export ProgramPredicates := P089_946G_almost_increasing_array_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32;  * i64;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as c), ((_ as dp0), ((_ as vals), ((_ as bit0), ((_ as bit1), (_ as bitX)))))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full_shape c n )
  **  (IntArray.full_shape dp0 n )
  **  (IntArray.full_shape vals (2 * n ) )
  **  (IntArray.full_shape bit0 ((2 * n ) + 1 ) )
  **  (IntArray.full_shape bit1 ((2 * n ) + 1 ) )
  **  (IntArray.full_shape bitX ((2 * n ) + 1 ) )))
  (fun '((_ as a), ((_ as n), ((_ as c), ((_ as dp0), ((_ as vals), ((_ as bit0), ((_ as bit1), (_ as bitX)))))))) retval =>
  (“ (Spec values retval ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full_shape c n )
  **  (IntArray.full_shape dp0 n )
  **  (IntArray.full_shape vals (2 * n ) )
  **  (IntArray.full_shape bit0 ((2 * n ) + 1 ) )
  **  (IntArray.full_shape bit1 ((2 * n ) + 1 ) )
  **  (IntArray.full_shape bitX ((2 * n ) + 1 ) )))
  F.
End WithCEnv.
End solver.
Module rank_of.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (total: Z),
ALL (vals_l: (@list Z)),
HoareFun ([i64;  * i32; i32], i32)%ctype
  (fun '((_ as v), ((_ as vals), (_ as nvals))) =>
  (“ (1 <= nvals) ”
  &&  “ (nvals <= total) ”
  &&  “ (total <= 400000) ”
  &&  “ (((@Zlength Z) (vals_l)) = total) ”
  &&  “ ((-2000000000) <= v) ”
  &&  “ (v <= 2000000000) ”
  &&  “ (StrictIncPrefix vals_l nvals ) ”
  &&  “ (MemberPrefix vals_l nvals v ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < total)) -> (((-2000000000) <= (Znth k vals_l 0)) /\ ((Znth k vals_l 0) <= 2000000000))) ”
  &&  (IntArray.full vals total vals_l )))
  (fun '((_ as v), ((_ as vals), (_ as nvals))) retval =>
  (“ (RankResult vals_l nvals v retval ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= nvals) ”
  &&  (IntArray.full vals total vals_l )))
  F.
End WithCEnv.
End rank_of.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort.
Module qry.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (total: Z),
ALL (nvals: Z),
ALL (bit_l: (@list Z)),
ALL (m: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as bit), (_ as i)) =>
  (“ (1 <= nvals) ”
  &&  “ ((nvals + 1 ) <= total) ”
  &&  “ (total <= 400001) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nvals) ”
  &&  “ (((@Zlength Z) (bit_l)) = total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < total)) -> (((-1000000000) <= (Znth k bit_l 0)) /\ ((Znth k bit_l 0) <= 1000000000))) ”
  &&  “ (MaxBitRep m bit_l nvals ) ”
  &&  (IntArray.full bit total bit_l )))
  (fun '((_ as bit), (_ as i)) retval =>
  (“ (retval = (RangeMax (m) (1) ((i + 1 )))) ”
  &&  “ ((-1000000000) <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  (IntArray.full bit total bit_l )))
  F.
End WithCEnv.
End qry.
Module upd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (total: Z),
ALL (bit_l: (@list Z)),
ALL (m: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as bit), ((_ as nvals), ((_ as i), (_ as v)))) =>
  (“ (1 <= nvals) ”
  &&  “ ((nvals + 1 ) <= total) ”
  &&  “ (total <= 400001) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= nvals) ”
  &&  “ ((-1000000000) <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (((@Zlength Z) (bit_l)) = total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < total)) -> (((-1000000000) <= (Znth k bit_l 0)) /\ ((Znth k bit_l 0) <= 1000000000))) ”
  &&  “ (MaxBitRep m bit_l nvals ) ”
  &&  (IntArray.full bit total bit_l )))
  (fun '((_ as bit), ((_ as nvals), ((_ as i), (_ as v)))) (_ : unit) =>
  (EX (bit_l1: (@list Z)) ,
  “ (((@Zlength Z) (bit_l1)) = total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < total)) -> (((-1000000000) <= (Znth k bit_l1 0)) /\ ((Znth k bit_l1 0) <= 1000000000))) ”
  &&  “ (MaxBitRep (MaxBitInsert (m) (i) (v)) bit_l1 nvals ) ”
  &&  (IntArray.full bit total bit_l1 )))
  F.
End WithCEnv.
End upd.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module rank_of.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rank_of" ) ) Specs.rank_of.default.
End WithCEnv.
End rank_of.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End WithCEnv.
End quicksort.
Module qry.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qry" ) ) Specs.qry.default.
End WithCEnv.
End qry.
Module upd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "upd" ) ) Specs.upd.default.
End WithCEnv.
End upd.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
