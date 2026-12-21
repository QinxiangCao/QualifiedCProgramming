From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P085_498D_traffic_jams_in_the_land_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.
Module Export ProgramPredicates := P085_498D_traffic_jams_in_the_land_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32;  * i8;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (periods: (@list Z)),
ALL (kinds: (@list Z)),
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
ALL (queries: (@list ((Z * Z) * Z))),
HoareFun ([i32;  * i32; i32;  * i8;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as a), ((_ as q), ((_ as type), ((_ as qx), ((_ as qy), (_ as out))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (periods))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (q = ((@Zlength Z) (kinds))) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6)))) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
  **  (IntArray2.undef_full ( &( "seg" ) ) 400020 60 )))
  (fun '((_ as n), ((_ as a), ((_ as q), ((_ as type), ((_ as qx), ((_ as qy), (_ as out))))))) retval =>
  (EX (answers: (@list Z))  (cells: (@list (@list (@option Z)))) ,
  “ (Spec periods queries answers ) ”
  &&  “ (retval = ((@Zlength Z) (answers))) ”
  &&  “ (((@Zlength (@list (@option Z))) (cells)) = 400020) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 400020)) -> (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (cells) ((@nil (@option Z)))))) = 60)) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out retval answers )
  **  (IntArray.undef_seg out retval q )
  **  (IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1 ) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  F.
End WithCEnv.
End solver.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (cells: (@list (@list (@option Z)))),
ALL (arr: (@list Z)),
ALL (n: Z),
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as v), ((_ as lo), ((_ as hi), ((_ as ql), ((_ as qr), (_ as t)))))) =>
  (“ (NodeFits v lo hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ (lo <= qr) ”
  &&  “ (ql <= hi) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  (fun '((_ as v), ((_ as lo), ((_ as hi), ((_ as ql), ((_ as qr), (_ as t)))))) retval =>
  (“ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  F.
End WithCEnv.
End query.
Module update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (cells: (@list (@list (@option Z)))),
ALL (arr: (@list Z)),
ALL (n: Z),
HoareFun ([i32; i32; i32; i32], void)%ctype
  (fun '((_ as v), ((_ as lo), ((_ as hi), (_ as pos)))) =>
  (“ (NodeFits v lo hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (lo <= pos) ”
  &&  “ (pos <= hi) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeStaleAt cells arr v lo hi pos ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  (fun '((_ as v), ((_ as lo), ((_ as hi), (_ as pos)))) (_ : unit) =>
  (EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )))
  F.
End WithCEnv.
End update.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], void)%ctype :=
  fun F =>
ALL (cells: (@list (@list (@option Z)))),
ALL (arr: (@list Z)),
ALL (n: Z),
HoareFun ([i32; i32; i32], void)%ctype
  (fun '((_ as v), ((_ as lo), (_ as hi))) =>
  (“ (NodeFits v lo hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  (fun '((_ as v), ((_ as lo), (_ as hi))) (_ : unit) =>
  (EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )))
  F.
End WithCEnv.
End build.
Module pull.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
ALL (cells: (@list (@list (@option Z)))),
ALL (arr: (@list Z)),
ALL (lo: Z),
ALL (mid: Z),
ALL (hi: Z),
HoareFun ([i32], void)%ctype
  (fun v =>
  (“ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )))
  (fun v (_ : unit) =>
  (EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) ) ”
  &&  “ (RowsAgreeExcept v cells cells1 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )))
  F.
End WithCEnv.
End pull.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End WithCEnv.
End query.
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
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
