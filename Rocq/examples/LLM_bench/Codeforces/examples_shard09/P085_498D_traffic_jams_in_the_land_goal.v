From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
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
End solver.
Module query.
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
End query.
Module update.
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
End update.
Module build.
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
End build.
Module pull.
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
End pull.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module query.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End query.
Module update.
Definition default : Assertion :=
  func_ptr_spec ( &( "update" ) ) Specs.update.default.
End update.
Module build.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End build.
Module pull.
Definition default : Assertion :=
  func_ptr_spec ( &( "pull" ) ) Specs.pull.default.
End pull.
End FnPtrSpec.

(*----- Function pull -----*)

Definition pull_safety_wit_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr )) (PreH9 : (CellsShaped cells )) (PreH10 : (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH11 : (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pull_safety_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r <= 60)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cellsr )) (PreH12 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH13 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH14 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH15 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition pull_safety_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition pull_safety_wit_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pull_safety_wit_5 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )) ”
).

Definition pull_safety_wit_5_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) ) <= INT_MAX) ”
.

Definition pull_safety_wit_5_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ ((INT_MIN) <= (left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )) ”
.

Definition pull_safety_wit_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (((r + left ) <> (INT_MIN)) \/ (60 <> (-1))) ”
  &&  “ (60 <> 0) ”
.

Definition pull_safety_wit_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r + left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + left )) ”
.

Definition pull_safety_wit_8 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition pull_safety_wit_9 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition pull_safety_wit_10 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pull_safety_wit_11 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pull_safety_wit_12 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition pull_safety_wit_13 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition pull_safety_wit_14 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pull_entail_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr )) (PreH9 : (CellsShaped cells )) (PreH10 : (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH11 : (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  EX (cellsr: (@list (@list (@option Z)))) ,
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) 0 ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr )) (PreH9 : (CellsShaped cells )) (PreH10 : (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH11 : (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells ) ”
  &&  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (hi)) 0 ) ”
  &&  emp
).

Definition pull_entail_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr )) (PreH9 : (CellsShaped cells )) (PreH10 : (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH11 : (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )),
  (RowsAgreeExcept v cells cells )
.

Definition pull_entail_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z)  (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr )) (PreH9 : (CellsShaped cells )) (PreH10 : (RowIs cells (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH11 : (RowIs cells ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )),
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (hi)) 0 )
.

Definition pull_entail_wit_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= r) ”
  &&  “ (r < 60) ”
  &&  “ ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  “ (1 <= (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))) ”
  &&  “ ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) <= (2 * ((mid - lo ) + 1 ) )) ”
  &&  “ (0 <= ((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) )) ”
  &&  “ (((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowIs cellsr_2 (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr_2 ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) ) < 60) ”
  &&  “ (0 <= ((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) )) ”
  &&  “ ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) <= (2 * ((mid - lo ) + 1 ) )) ”
  &&  “ (1 <= (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))) ”
  &&  “ ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  emp
).

Definition pull_entail_wit_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) )
.

Definition pull_entail_wit_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (hi)) r )
.

Definition pull_entail_wit_2_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (RowIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )
.

Definition pull_entail_wit_2_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (RowIs (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) (2 * v ) (NodeSlice (arr) (lo) (mid)) )
.

Definition pull_entail_wit_2_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row ((2 * v )) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r))))) ((Znth (2 * v ) cellsr inhabitant)))) (cellsr)) )
.

Definition pull_entail_wit_2_split_goal_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) ) < 60)
.

Definition pull_entail_wit_2_split_goal_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (0 <= ((r + (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) ) % ( 60 ) ))
.

Definition pull_entail_wit_2_split_goal_8 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) <= (2 * ((mid - lo ) + 1 ) ))
.

Definition pull_entail_wit_2_split_goal_9 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (1 <= (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)))
.

Definition pull_entail_wit_2_split_goal_10 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  ((Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r)))
.

Definition pull_entail_wit_3 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowIs cellsr_2 (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr_2 ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) ) ”
  &&  emp
).

Definition pull_entail_wit_3_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) )
.

Definition pull_entail_wit_3_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) v (NodeSlice (arr) (lo) (hi)) (r + 1 ) )
.

Definition pull_entail_wit_3_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )
.

Definition pull_entail_wit_3_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) (2 * v ) (NodeSlice (arr) (lo) (mid)) )
.

Definition pull_entail_wit_3_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) ((left + (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))) )))) ((Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant)))) ((Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)))) )
.

Definition pull_return_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) ) ”
  &&  “ (RowsAgreeExcept v cells cells1 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowIs cellsr v (NodeSlice (arr) (lo) (hi)) ) ”
  &&  emp
).

Definition pull_return_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (RowIs cellsr v (NodeSlice (arr) (lo) (hi)) )
.

Definition pull_partial_solve_wit_1_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth (2 * v ) cellsr inhabitant) r ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (r >= INT_MIN)) (PreH4 : (v >= INT_MIN)) (PreH5 : (r < 60)) (PreH6 : (1 <= v)) (PreH7 : (((2 * v ) + 1 ) < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= mid)) (PreH10 : (mid < hi)) (PreH11 : (hi <= ((@Zlength Z) (arr)))) (PreH12 : (((@Zlength Z) (arr)) <= 100000)) (PreH13 : (0 <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth (2 * v ) cellsr inhabitant) r ) ”
).

Definition pull_partial_solve_wit_1_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (r >= INT_MIN)) (PreH4 : (v >= INT_MIN)) (PreH5 : (r < 60)) (PreH6 : (1 <= v)) (PreH7 : (((2 * v ) + 1 ) < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= mid)) (PreH10 : (mid < hi)) (PreH11 : (hi <= ((@Zlength Z) (arr)))) (PreH12 : (((@Zlength Z) (arr)) <= 100000)) (PreH13 : (0 <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth (2 * v ) cellsr inhabitant) r ) ”
.

Definition pull_partial_solve_wit_1_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v ) + 1 ) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Z) (arr)))) (PreH8 : (((@Zlength Z) (arr)) <= 100000)) (PreH9 : (0 <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cellsr )) (PreH13 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH14 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH16 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (r < 60) ”
  &&  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + ((2 * v ) * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |-> (Array2.mixed_val ((Znth (2 * v ) cellsr inhabitant)) (r)))
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + ((2 * v ) * (60 * sizeof(INT)))) r 0 60 (Znth (2 * v ) cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) (2 * v ) 0 400020 60 cellsr )
.

Definition pull_partial_solve_wit_1 := pull_partial_solve_wit_1_pure -> pull_partial_solve_wit_1_aux.

Definition pull_partial_solve_wit_2_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth ((2 * v ) + 1 ) cellsr inhabitant) ((r + left ) % ( 60 ) ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (left <= INT_MAX)) (PreH2 : (r <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (r >= INT_MIN)) (PreH6 : (v >= INT_MIN)) (PreH7 : (1 <= v)) (PreH8 : (((2 * v ) + 1 ) < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= mid)) (PreH11 : (mid < hi)) (PreH12 : (hi <= ((@Zlength Z) (arr)))) (PreH13 : (((@Zlength Z) (arr)) <= 100000)) (PreH14 : (0 <= r)) (PreH15 : (r < 60)) (PreH16 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH17 : (1 <= left)) (PreH18 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH19 : (0 <= ((r + left ) % ( 60 ) ))) (PreH20 : (((r + left ) % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cellsr )) (PreH23 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH24 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH25 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH26 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth ((2 * v ) + 1 ) cellsr inhabitant) ((r + left ) % ( 60 ) ) ) ”
).

Definition pull_partial_solve_wit_2_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (left <= INT_MAX)) (PreH2 : (r <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (r >= INT_MIN)) (PreH6 : (v >= INT_MIN)) (PreH7 : (1 <= v)) (PreH8 : (((2 * v ) + 1 ) < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= mid)) (PreH11 : (mid < hi)) (PreH12 : (hi <= ((@Zlength Z) (arr)))) (PreH13 : (((@Zlength Z) (arr)) <= 100000)) (PreH14 : (0 <= r)) (PreH15 : (r < 60)) (PreH16 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH17 : (1 <= left)) (PreH18 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH19 : (0 <= ((r + left ) % ( 60 ) ))) (PreH20 : (((r + left ) % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cellsr )) (PreH23 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH24 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH25 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH26 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (Array2.mixed_def (Znth ((2 * v ) + 1 ) cellsr inhabitant) ((r + left ) % ( 60 ) ) ) ”
.

Definition pull_partial_solve_wit_2_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= r) ”
  &&  “ (r < 60) ”
  &&  “ (left = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= (2 * ((mid - lo ) + 1 ) )) ”
  &&  “ (0 <= ((r + left ) % ( 60 ) )) ”
  &&  “ (((r + left ) % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (((2 * v ) + 1 ) * (60 * sizeof(INT)))) + (((r + left ) % ( 60 ) ) * sizeof(INT)))) # Int  |-> (Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) ))))
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (((2 * v ) + 1 ) * (60 * sizeof(INT)))) ((r + left ) % ( 60 ) ) 0 60 (Znth ((2 * v ) + 1 ) cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) ((2 * v ) + 1 ) 0 400020 60 cellsr )
.

Definition pull_partial_solve_wit_2 := pull_partial_solve_wit_2_pure -> pull_partial_solve_wit_2_aux.

Definition pull_partial_solve_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (lo: Z) (mid: Z) (hi: Z) (v: Z) (cellsr: (@list (@list (@option Z)))) (r: Z) (left: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= v)) (PreH2 : (((2 * v ) + 1 ) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Z) (arr)))) (PreH7 : (((@Zlength Z) (arr)) <= 100000)) (PreH8 : (0 <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo ) + 1 ) ))) (PreH13 : (0 <= ((r + left ) % ( 60 ) ))) (PreH14 : (((r + left ) % ( 60 ) ) < 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) )) (PreH18 : (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
|--
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (0 <= r) ”
  &&  “ (r < 60) ”
  &&  “ (left = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= (2 * ((mid - lo ) + 1 ) )) ”
  &&  “ (0 <= ((r + left ) % ( 60 ) )) ”
  &&  “ (((r + left ) % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowIs cellsr (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cellsr ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) r 0 60 (Znth v (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 (Array2.replace_mixed_row (((2 * v ) + 1 )) (((@replace_Znth (@option Z)) (((r + left ) % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth ((2 * v ) + 1 ) cellsr inhabitant)) (((r + left ) % ( 60 ) )))))) ((Znth ((2 * v ) + 1 ) cellsr inhabitant)))) (cellsr)) )
.

(*----- Function build -----*)

Definition build_safety_wit_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= n)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH12 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH13 : (0 <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cellsr )) (PreH17 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH18 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition build_safety_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition build_safety_wit_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition build_safety_wit_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r <> (INT_MIN)) \/ ((Znth (lo - 1 ) arr 0) <> (-1))) ”
  &&  “ ((Znth (lo - 1 ) arr 0) <> 0) ”
.

Definition build_safety_wit_8 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_9 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_10 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_11 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition build_safety_wit_12 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
).

Definition build_safety_wit_12_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
.

Definition build_safety_wit_12_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= (lo + hi )) ”
.

Definition build_safety_wit_13 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_14 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
).

Definition build_safety_wit_14_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
.

Definition build_safety_wit_14_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= (2 * v )) ”
.

Definition build_safety_wit_15 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_16 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
).

Definition build_safety_wit_16_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
.

Definition build_safety_wit_16_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition build_safety_wit_17 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
).

Definition build_safety_wit_17_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
.

Definition build_safety_wit_17_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition build_safety_wit_18 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
).

Definition build_safety_wit_18_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((2 * v ) <= INT_MAX) ”
.

Definition build_safety_wit_18_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((INT_MIN) <= (2 * v )) ”
.

Definition build_safety_wit_19 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_20 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_21 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_entail_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  EX (cellsr: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) 0 ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells ) ”
  &&  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) 0 ) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (1 <= lo) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= v) ”
  &&  emp
).

Definition build_entail_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (RowsAgreeExcept v cells cells )
.

Definition build_entail_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) 0 )
.

Definition build_entail_wit_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)
.

Definition build_entail_wit_1_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))
.

Definition build_entail_wit_1_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (1 <= lo)
.

Definition build_entail_wit_1_split_goal_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (v < 400020)
.

Definition build_entail_wit_1_split_goal_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (1 <= v)
.

Definition build_entail_wit_2_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  emp
).

Definition build_entail_wit_2_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition build_entail_wit_2_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) )
.

Definition build_entail_wit_2_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition build_entail_wit_2_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  emp
).

Definition build_entail_wit_2_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition build_entail_wit_2_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) )
.

Definition build_entail_wit_2_2_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition build_entail_wit_3 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2 )
|--
  EX (cells2: (@list (@list (@option Z)))) ,
  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((lo + hi ) ÷ 2 ) = ((lo + hi ) ÷ 2 )) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (TreeOK cells2 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (TreeOK cells2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1_2 ) ”
  &&  “ (TreeOK cells1_2 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (1 <= lo) ”
  &&  emp
).

Definition build_entail_wit_3_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (CellsAgreeOutside v lo hi cells cells1_2 )
.

Definition build_entail_wit_3_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (TreeOK cells1_2 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )
.

Definition build_entail_wit_3_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (((2 * v ) + 1 ) < 400020)
.

Definition build_entail_wit_3_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (((lo + hi ) ÷ 2 ) < hi)
.

Definition build_entail_wit_3_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (lo <= ((lo + hi ) ÷ 2 ))
.

Definition build_entail_wit_3_split_goal_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z)))) (cells1_2: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1_2 )) (PreH2 : (TreeOK cells1_2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells1 cells1_2 )) (PreH4 : (CellsShaped cells1 )) (PreH5 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH6 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH7 : (lo <> hi)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )),
  (1 <= lo)
.

Definition build_return_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr ) ”
  &&  “ (TreeOK cellsr arr v lo lo ) ”
  &&  emp
).

Definition build_return_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (CellsAgreeOutside v lo lo cells cellsr )
.

Definition build_return_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (TreeOK cellsr arr v lo lo )
.

Definition build_return_wit_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (((2 * v ) + 1 ) < 400020)) (PreH14 : (PeriodsOK arr )) (PreH15 : (CellsShaped cells2 )) (PreH16 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH17 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH18 : (CellsAgreeOutside v lo hi cells cells2 )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cells1_2: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1_2 ) ”
  &&  “ (TreeOK cells1_2 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (((2 * v ) + 1 ) < 400020)) (PreH14 : (PeriodsOK arr )) (PreH15 : (CellsShaped cells2 )) (PreH16 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH17 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH18 : (CellsAgreeOutside v lo hi cells cells2 )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  emp
).

Definition build_return_wit_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (((2 * v ) + 1 ) < 400020)) (PreH14 : (PeriodsOK arr )) (PreH15 : (CellsShaped cells2 )) (PreH16 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH17 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH18 : (CellsAgreeOutside v lo hi cells cells2 )),
  (CellsAgreeOutside v lo hi cells cells1 )
.

Definition build_return_wit_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (((2 * v ) + 1 ) < 400020)) (PreH14 : (PeriodsOK arr )) (PreH15 : (CellsShaped cells2 )) (PreH16 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH17 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH18 : (CellsAgreeOutside v lo hi cells cells2 )),
  (TreeOK cells1 arr v lo hi )
.

Definition build_partial_solve_wit_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  (((( &( "a_" ) ) + (lo * sizeof(INT)))) # Int  |-> (Znth (lo - 1 ) arr 0))
  **  (IntArray.missing_i ( &( "a_" ) ) lo 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
.

Definition build_partial_solve_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0) ”
  &&  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) r 0 60 (Znth v cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 cellsr )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition build_partial_solve_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0) ”
  &&  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) r 0 60 (Znth v cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 cellsr )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition build_partial_solve_wit_4_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH9 : (lo <> hi)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
).

Definition build_partial_solve_wit_4_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH9 : (lo <> hi)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition build_partial_solve_wit_4_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH9 : (lo <> hi)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr )) (PreH16 : (CellsShaped cells )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) ÷ 2 ) <= n) ”
.

Definition build_partial_solve_wit_4_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr )) (PreH8 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (lo <> hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition build_partial_solve_wit_4 := build_partial_solve_wit_4_pure -> build_partial_solve_wit_4_aux.

Definition build_partial_solve_wit_5_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH9 : (CellsShaped cells1 )) (PreH10 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH11 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
).

Definition build_partial_solve_wit_5_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH9 : (CellsShaped cells1 )) (PreH10 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH11 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition build_partial_solve_wit_5_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (lo <> hi)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Z) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells1 ) ”
  &&  “ (CellsShaped cells1 ) ”
  &&  “ (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 ) ”
  &&  “ (lo <> hi) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
.

Definition build_partial_solve_wit_5 := build_partial_solve_wit_5_pure -> build_partial_solve_wit_5_aux.

Definition build_partial_solve_wit_6_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Z) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = ((lo + hi ) ÷ 2 ))) (PreH10 : (((2 * v ) + 1 ) < 400020)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cells2 )) (PreH13 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH14 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH15 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
  &&  “ (1 <= v) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi )) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = ((lo + hi ) ÷ 2 ))) (PreH18 : (((2 * v ) + 1 ) < 400020)) (PreH19 : (PeriodsOK arr )) (PreH20 : (CellsShaped cells2 )) (PreH21 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH22 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH23 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
  &&  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
).

Definition build_partial_solve_wit_6_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi )) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = ((lo + hi ) ÷ 2 ))) (PreH18 : (((2 * v ) + 1 ) < 400020)) (PreH19 : (PeriodsOK arr )) (PreH20 : (CellsShaped cells2 )) (PreH21 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH22 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH23 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
.

Definition build_partial_solve_wit_6_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi )) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = ((lo + hi ) ÷ 2 ))) (PreH18 : (((2 * v ) + 1 ) < 400020)) (PreH19 : (PeriodsOK arr )) (PreH20 : (CellsShaped cells2 )) (PreH21 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH22 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH23 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
.

Definition build_partial_solve_wit_6_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi )) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = ((lo + hi ) ÷ 2 ))) (PreH18 : (((2 * v ) + 1 ) < 400020)) (PreH19 : (PeriodsOK arr )) (PreH20 : (CellsShaped cells2 )) (PreH21 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH22 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH23 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
.

Definition build_partial_solve_wit_6_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Z) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = ((lo + hi ) ÷ 2 ))) (PreH10 : (((2 * v ) + 1 ) < 400020)) (PreH11 : (PeriodsOK arr )) (PreH12 : (CellsShaped cells2 )) (PreH13 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH14 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH15 : (CellsAgreeOutside v lo hi cells cells2 )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (mid = ((lo + hi ) ÷ 2 )) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (TreeOK cells2 arr (2 * v ) lo mid ) ”
  &&  “ (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells2 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition build_partial_solve_wit_6 := build_partial_solve_wit_6_pure -> build_partial_solve_wit_6_aux.

(*----- Function update -----*)

Definition update_safety_wit_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition update_safety_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (lo = hi)) (PreH2 : (lo = pos)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH13 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH14 : (0 <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cellsr )) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH19 : (RowsAgreeExcept v cells cellsr )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition update_safety_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition update_safety_wit_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition update_safety_wit_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition update_safety_wit_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition update_safety_wit_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r <> (INT_MIN)) \/ ((Znth (lo - 1 ) arr 0) <> (-1))) ”
  &&  “ ((Znth (lo - 1 ) arr 0) <> 0) ”
.

Definition update_safety_wit_8 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition update_safety_wit_9 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition update_safety_wit_10 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition update_safety_wit_11 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition update_safety_wit_12 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
).

Definition update_safety_wit_12_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
.

Definition update_safety_wit_12_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= (lo + hi )) ”
.

Definition update_safety_wit_13 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo <> hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition update_safety_wit_14 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
).

Definition update_safety_wit_14_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
.

Definition update_safety_wit_14_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= (2 * v )) ”
.

Definition update_safety_wit_15 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition update_safety_wit_16 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition update_safety_wit_17 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
).

Definition update_safety_wit_17_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
.

Definition update_safety_wit_17_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition update_safety_wit_18 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
).

Definition update_safety_wit_18_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
.

Definition update_safety_wit_18_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((INT_MIN) <= (2 * v )) ”
.

Definition update_safety_wit_19 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition update_safety_wit_20 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition update_safety_wit_21 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition update_entail_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  EX (cellsr: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) 0 ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells ) ”
  &&  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) 0 ) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (1 <= lo) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= v) ”
  &&  emp
).

Definition update_entail_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (RowsAgreeExcept v cells cells )
.

Definition update_entail_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) 0 )
.

Definition update_entail_wit_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)
.

Definition update_entail_wit_1_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))
.

Definition update_entail_wit_1_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (1 <= lo)
.

Definition update_entail_wit_1_split_goal_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (v < 400020)
.

Definition update_entail_wit_1_split_goal_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Z) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr )) (PreH10 : (CellsShaped cells )) (PreH11 : (TreeStaleAt cells arr v lo hi pos )),
  (1 <= v)
.

Definition update_entail_wit_2_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  emp
).

Definition update_entail_wit_2_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition update_entail_wit_2_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) )
.

Definition update_entail_wit_2_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (2))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition update_entail_wit_2_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cellsr_2: (@list (@list (@option Z)))) ,
  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr_2 ) ”
  &&  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1 ) ) ”
  &&  “ (RowsAgreeExcept v cells cellsr_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  “ (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) ) ”
  &&  “ (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) ) ”
  &&  emp
).

Definition update_entail_wit_2_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (RowsAgreeExcept v cells (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition update_entail_wit_2_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (RowPrefixIs (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1 ) )
.

Definition update_entail_wit_2_2_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (CellsShaped (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) (r) (((@Some Z) (1))) ((Znth v cellsr inhabitant)))) (cellsr)) )
.

Definition update_entail_wit_3_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
|--
  EX (cells2: (@list (@list (@option Z)))) ,
  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((lo + hi ) ÷ 2 ) = ((lo + hi ) ÷ 2 )) ”
  &&  “ (lo <= pos) ”
  &&  “ (pos <= hi) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (TreeOK cells2 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (TreeOK cells2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  “ (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (1 <= lo) ”
  &&  emp
).

Definition update_entail_wit_3_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (CellsAgreeOutside v lo hi cells cells1 )
.

Definition update_entail_wit_3_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )
.

Definition update_entail_wit_3_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (((2 * v ) + 1 ) < 400020)
.

Definition update_entail_wit_3_1_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (((lo + hi ) ÷ 2 ) < hi)
.

Definition update_entail_wit_3_1_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )) (PreH3 : (CellsAgreeOutside (2 * v ) lo ((lo + hi ) ÷ 2 ) cells cells1 )) (PreH4 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (1 <= lo)
.

Definition update_entail_wit_3_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
|--
  EX (cells2: (@list (@list (@option Z)))) ,
  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((lo + hi ) ÷ 2 ) = ((lo + hi ) ÷ 2 )) ”
  &&  “ (lo <= pos) ”
  &&  “ (pos <= hi) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (TreeOK cells2 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (TreeOK cells2 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  “ (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (1 <= lo) ”
  &&  emp
).

Definition update_entail_wit_3_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (CellsAgreeOutside v lo hi cells cells1 )
.

Definition update_entail_wit_3_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (TreeOK cells1 arr (2 * v ) lo ((lo + hi ) ÷ 2 ) )
.

Definition update_entail_wit_3_2_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (((2 * v ) + 1 ) < 400020)
.

Definition update_entail_wit_3_2_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (lo <= ((lo + hi ) ÷ 2 ))
.

Definition update_entail_wit_3_2_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi )) (PreH3 : (CellsAgreeOutside ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi cells cells1 )) (PreH4 : (pos > ((lo + hi ) ÷ 2 ))) (PreH5 : (lo <> hi)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeStaleAt cells arr v lo hi pos )),
  (1 <= lo)
.

Definition update_return_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  EX (cells1: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr ) ”
  &&  “ (TreeOK cellsr arr v lo lo ) ”
  &&  emp
).

Definition update_return_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (CellsAgreeOutside v lo lo cells cellsr )
.

Definition update_return_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (TreeOK cellsr arr v lo lo )
.

Definition update_return_wit_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v ) + 1 ) < 400020)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cells2 )) (PreH18 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH19 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH20 : (CellsAgreeOutside v lo hi cells cells2 )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  EX (cells1_2: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells1_2 ) ”
  &&  “ (TreeOK cells1_2 arr v lo hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells1_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2 )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v ) + 1 ) < 400020)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cells2 )) (PreH18 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH19 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH20 : (CellsAgreeOutside v lo hi cells cells2 )),
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1 ) ”
  &&  “ (TreeOK cells1 arr v lo hi ) ”
  &&  emp
).

Definition update_return_wit_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v ) + 1 ) < 400020)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cells2 )) (PreH18 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH19 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH20 : (CellsAgreeOutside v lo hi cells cells2 )),
  (CellsAgreeOutside v lo hi cells cells1 )
.

Definition update_return_wit_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)) )) (PreH3 : (RowsAgreeExcept v cells2 cells1 )) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = ((lo + hi ) ÷ 2 ))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v ) + 1 ) < 400020)) (PreH16 : (PeriodsOK arr )) (PreH17 : (CellsShaped cells2 )) (PreH18 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH19 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH20 : (CellsAgreeOutside v lo hi cells cells2 )),
  (TreeOK cells1 arr v lo hi )
.

Definition update_partial_solve_wit_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH14 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH15 : (0 <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr )) (PreH18 : (CellsShaped cellsr )) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH20 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  (((( &( "a_" ) ) + (lo * sizeof(INT)))) # Int  |-> (Znth (lo - 1 ) arr 0))
  **  (IntArray.missing_i ( &( "a_" ) ) lo 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
.

Definition update_partial_solve_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r % ( (Znth (lo - 1 ) arr 0) ) ) = 0) ”
  &&  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) r 0 60 (Znth v cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 cellsr )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition update_partial_solve_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cellsr: (@list (@list (@option Z)))) (r: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0)) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0)))) (PreH15 : (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6)) (PreH16 : (0 <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr )) (PreH19 : (CellsShaped cellsr )) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r )) (PreH21 : (RowsAgreeExcept v cells cellsr )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr )
|--
  “ ((r % ( (Znth (lo - 1 ) arr 0) ) ) <> 0) ”
  &&  “ (r < 60) ”
  &&  “ (lo = hi) ”
  &&  “ (lo = pos) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= n) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (2 <= ((@Znth Z) ((lo - 1 )) (arr) (0))) ”
  &&  “ (((@Znth Z) ((lo - 1 )) (arr) (0)) <= 6) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cellsr ) ”
  &&  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r ) ”
  &&  “ (RowsAgreeExcept v cells cellsr ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) r 0 60 (Znth v cellsr inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 cellsr )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition update_partial_solve_wit_4_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) pos ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (TreeStaleAt cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) pos ) ”
).

Definition update_partial_solve_wit_4_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition update_partial_solve_wit_4_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) ÷ 2 ) <= n) ”
.

Definition update_partial_solve_wit_4_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) pos ) ”
.

Definition update_partial_solve_wit_4_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (lo <= pos) ”
  &&  “ (pos <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeStaleAt cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) pos ) ”
  &&  “ (pos <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (lo <> hi) ”
  &&  “ (NodeFits v lo hi ) ”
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
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition update_partial_solve_wit_4 := update_partial_solve_wit_4_pure -> update_partial_solve_wit_4_aux.

Definition update_partial_solve_wit_5_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi pos ) ”
  &&  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos > ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (TreeStaleAt cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi pos ) ”
).

Definition update_partial_solve_wit_5_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos > ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition update_partial_solve_wit_5_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH11 : (pos > ((lo + hi ) ÷ 2 ))) (PreH12 : (lo <> hi)) (PreH13 : (NodeFits v lo hi )) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Z) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeStaleAt cells arr v lo hi pos )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi pos ) ”
.

Definition update_partial_solve_wit_5_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z)  (PreH1 : (pos > ((lo + hi ) ÷ 2 ))) (PreH2 : (lo <> hi)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Z) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr )) (PreH11 : (CellsShaped cells )) (PreH12 : (TreeStaleAt cells arr v lo hi pos )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= pos) ”
  &&  “ (pos <= hi) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeStaleAt cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi pos ) ”
  &&  “ (pos > ((lo + hi ) ÷ 2 )) ”
  &&  “ (lo <> hi) ”
  &&  “ (NodeFits v lo hi ) ”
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
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition update_partial_solve_wit_5 := update_partial_solve_wit_5_pure -> update_partial_solve_wit_5_aux.

Definition update_partial_solve_wit_6_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Z) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = ((lo + hi ) ÷ 2 ))) (PreH10 : (lo <= pos)) (PreH11 : (pos <= hi)) (PreH12 : (((2 * v ) + 1 ) < 400020)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells2 )) (PreH15 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH16 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH17 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
  &&  “ (1 <= v) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = ((lo + hi ) ÷ 2 ))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v ) + 1 ) < 400020)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells2 )) (PreH25 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH26 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH27 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
  &&  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
).

Definition update_partial_solve_wit_6_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = ((lo + hi ) ÷ 2 ))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v ) + 1 ) < 400020)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells2 )) (PreH25 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH26 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH27 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
.

Definition update_partial_solve_wit_6_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = ((lo + hi ) ÷ 2 ))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v ) + 1 ) < 400020)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells2 )) (PreH25 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH26 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH27 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (((lo + hi ) ÷ 2 ))) ) ”
.

Definition update_partial_solve_wit_6_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = ((lo + hi ) ÷ 2 ))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v ) + 1 ) < 400020)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells2 )) (PreH25 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH26 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH27 : (CellsAgreeOutside v lo hi cells cells2 )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi)) ) ”
.

Definition update_partial_solve_wit_6_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (pos: Z) (cells2: (@list (@list (@option Z)))) (mid: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Z) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = ((lo + hi ) ÷ 2 ))) (PreH10 : (lo <= pos)) (PreH11 : (pos <= hi)) (PreH12 : (((2 * v ) + 1 ) < 400020)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells2 )) (PreH15 : (TreeOK cells2 arr (2 * v ) lo mid )) (PreH16 : (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi )) (PreH17 : (CellsAgreeOutside v lo hi cells cells2 )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
|--
  “ (1 <= v) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= ((@Zlength Z) (arr))) ”
  &&  “ (((@Zlength Z) (arr)) <= 100000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (RowIs cells2 (2 * v ) (NodeSlice (arr) (lo) (mid)) ) ”
  &&  “ (RowIs cells2 ((2 * v ) + 1 ) (NodeSlice (arr) ((mid + 1 )) (hi)) ) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= mid) ”
  &&  “ (mid < hi) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (mid = ((lo + hi ) ÷ 2 )) ”
  &&  “ (lo <= pos) ”
  &&  “ (pos <= hi) ”
  &&  “ (((2 * v ) + 1 ) < 400020) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells2 ) ”
  &&  “ (TreeOK cells2 arr (2 * v ) lo mid ) ”
  &&  “ (TreeOK cells2 arr ((2 * v ) + 1 ) (mid + 1 ) hi ) ”
  &&  “ (CellsAgreeOutside v lo hi cells cells2 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2 )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition update_partial_solve_wit_6 := update_partial_solve_wit_6_pure -> update_partial_solve_wit_6_aux.

(*----- Function query -----*)

Definition query_safety_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
).

Definition query_safety_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= INT_MAX) ”
.

Definition query_safety_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  “ ((INT_MIN) <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
.

Definition query_safety_wit_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t <> (INT_MIN)) \/ (60 <> (-1))) ”
  &&  “ (60 <> 0) ”
.

Definition query_safety_wit_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition query_safety_wit_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : (0 <= t)) (PreH17 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH18 : (0 <= (t % ( 60 ) ))) (PreH19 : ((t % ( 60 ) ) < 60)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition query_safety_wit_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : (0 <= t)) (PreH17 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH18 : (0 <= (t % ( 60 ) ))) (PreH19 : ((t % ( 60 ) ) < 60)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
.

Definition query_safety_wit_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi )) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Z) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : (0 <= t)) (PreH17 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH18 : (0 <= (t % ( 60 ) ))) (PreH19 : ((t % ( 60 ) ) < 60)) (PreH20 : (PeriodsOK arr )) (PreH21 : (CellsShaped cells )) (PreH22 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_7 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition query_safety_wit_8 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
.

Definition query_safety_wit_9 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_10 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_11 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_12 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_13 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_14 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition query_safety_wit_15 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition query_safety_wit_16 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_17 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_18 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_19 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_20 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition query_safety_wit_21 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition query_safety_wit_22 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_23 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_24 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_25 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_26 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_27 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_28 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_29 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_30 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition query_safety_wit_31 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition query_safety_wit_32 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_33 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_34 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_35 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_36 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((lo + hi ) ÷ 2 ) + 1 )) ”
.

Definition query_safety_wit_37 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (((2 * v ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * v ) + 1 )) ”
.

Definition query_safety_wit_38 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((2 * v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * v )) ”
.

Definition query_safety_wit_39 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_40 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_41 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_entail_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ (lo <= hi) ”
  &&  “ (1 <= lo) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= v) ”
  &&  emp
).

Definition query_entail_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  ((t % ( 60 ) ) < 60)
.

Definition query_entail_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (0 <= (t % ( 60 ) ))
.

Definition query_entail_wit_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (lo <= hi)
.

Definition query_entail_wit_1_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (1 <= lo)
.

Definition query_entail_wit_1_split_goal_5 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (v < 400020)
.

Definition query_entail_wit_1_split_goal_6 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (NodeFits v lo hi )) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Z) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : (0 <= t)) (PreH12 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH13 : (PeriodsOK arr )) (PreH14 : (CellsShaped cells )) (PreH15 : (TreeOK cells arr v lo hi )),
  (1 <= v)
.

Definition query_return_wit_1 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : (0 <= t)) (PreH25 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH26 : (0 <= (t % ( 60 ) ))) (PreH27 : ((t % ( 60 ) ) < 60)) (PreH28 : (PeriodsOK arr )) (PreH29 : (CellsShaped cells )) (PreH30 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval_2) ”
  &&  “ (retval_2 <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : (0 <= t)) (PreH25 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH26 : (0 <= (t % ( 60 ) ))) (PreH27 : ((t % ( 60 ) ) < 60)) (PreH28 : (PeriodsOK arr )) (PreH29 : (CellsShaped cells )) (PreH30 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (t <= (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval))) ”
  &&  “ ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_1_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : (0 <= t)) (PreH25 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH26 : (0 <= (t % ( 60 ) ))) (PreH27 : ((t % ( 60 ) ) < 60)) (PreH28 : (PeriodsOK arr )) (PreH29 : (CellsShaped cells )) (PreH30 : (TreeOK cells arr v lo hi )),
  ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_1_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : (0 <= t)) (PreH25 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH26 : (0 <= (t % ( 60 ) ))) (PreH27 : ((t % ( 60 ) ) < 60)) (PreH28 : (PeriodsOK arr )) (PreH29 : (CellsShaped cells )) (PreH30 : (TreeOK cells arr v lo hi )),
  (t <= (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))
.

Definition query_return_wit_1_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi )) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Z) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : (0 <= t)) (PreH25 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH26 : (0 <= (t % ( 60 ) ))) (PreH27 : ((t % ( 60 ) ) < 60)) (PreH28 : (PeriodsOK arr )) (PreH29 : (CellsShaped cells )) (PreH30 : (TreeOK cells arr v lo hi )),
  ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_2 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Z) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : (0 <= t)) (PreH26 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH27 : (0 <= (t % ( 60 ) ))) (PreH28 : ((t % ( 60 ) ) < 60)) (PreH29 : (PeriodsOK arr )) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval_2) ”
  &&  “ (retval_2 <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Z) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : (0 <= t)) (PreH26 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH27 : (0 <= (t % ( 60 ) ))) (PreH28 : ((t % ( 60 ) ) < 60)) (PreH29 : (PeriodsOK arr )) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (t <= (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval))) ”
  &&  “ ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_2_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Z) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : (0 <= t)) (PreH26 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH27 : (0 <= (t % ( 60 ) ))) (PreH28 : ((t % ( 60 ) ) < 60)) (PreH29 : (PeriodsOK arr )) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr v lo hi )),
  ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_2_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Z) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : (0 <= t)) (PreH26 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH27 : (0 <= (t % ( 60 ) ))) (PreH28 : ((t % ( 60 ) ) < 60)) (PreH29 : (PeriodsOK arr )) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr v lo hi )),
  (t <= (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))
.

Definition query_return_wit_2_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH7 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH8 : (qr > ((lo + hi ) ÷ 2 ))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi )) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Z) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : (0 <= t)) (PreH26 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH27 : (0 <= (t % ( 60 ) ))) (PreH28 : ((t % ( 60 ) ) < 60)) (PreH29 : (PeriodsOK arr )) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr v lo hi )),
  ((cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_3 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_3_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (retval <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_3_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_4 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_4_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (retval <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_4_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) ((((lo + hi ) ÷ 2 ) + 1 )) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ))) (PreH4 : (ql > ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_5 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : (0 <= t)) (PreH21 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH22 : (0 <= (t % ( 60 ) ))) (PreH23 : ((t % ( 60 ) ) < 60)) (PreH24 : (PeriodsOK arr )) (PreH25 : (CellsShaped cells )) (PreH26 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : (0 <= t)) (PreH21 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH22 : (0 <= (t % ( 60 ) ))) (PreH23 : ((t % ( 60 ) ) < 60)) (PreH24 : (PeriodsOK arr )) (PreH25 : (CellsShaped cells )) (PreH26 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_5_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : (0 <= t)) (PreH21 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH22 : (0 <= (t % ( 60 ) ))) (PreH23 : ((t % ( 60 ) ) < 60)) (PreH24 : (PeriodsOK arr )) (PreH25 : (CellsShaped cells )) (PreH26 : (TreeOK cells arr v lo hi )),
  (retval <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_5_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi )) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Z) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : (0 <= t)) (PreH21 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH22 : (0 <= (t % ( 60 ) ))) (PreH23 : ((t % ( 60 ) ) < 60)) (PreH24 : (PeriodsOK arr )) (PreH25 : (CellsShaped cells )) (PreH26 : (TreeOK cells arr v lo hi )),
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_6 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
).

Definition query_return_wit_6_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (retval <= (t + (2 * ((hi - lo ) + 1 ) ) ))
.

Definition query_return_wit_6_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))
.

Definition query_return_wit_7 :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  “ (t <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
  &&  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
  &&  “ (t <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
  &&  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
).

Definition query_return_wit_7_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) <= (t + (2 * ((hi - lo ) + 1 ) ) )) ”
.

Definition query_return_wit_7_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
|--
  “ (t <= (t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) )) ”
.

Definition query_return_wit_7_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
|--
  “ ((t + (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))) ) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
.

Definition query_return_wit_7_split_goal_spatial :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (Array2.replace_mixed_row (v) (((@replace_Znth (@option Z)) ((t % ( 60 ) )) (((@Some Z) ((Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) )))))) ((Znth v cells inhabitant)))) (cells)) )
|--
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_1_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (Array2.mixed_def (Znth v cells inhabitant) (t % ( 60 ) ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (t >= INT_MIN)) (PreH8 : (qr >= INT_MIN)) (PreH9 : (ql >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (v >= INT_MIN)) (PreH13 : (hi <= qr)) (PreH14 : (ql <= lo)) (PreH15 : (NodeFits v lo hi )) (PreH16 : (1 <= v)) (PreH17 : (v < 400020)) (PreH18 : (1 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi <= n)) (PreH21 : (n = ((@Zlength Z) (arr)))) (PreH22 : (1 <= n)) (PreH23 : (n <= 100000)) (PreH24 : (1 <= ql)) (PreH25 : (ql <= qr)) (PreH26 : (qr <= n)) (PreH27 : (lo <= qr)) (PreH28 : (ql <= hi)) (PreH29 : (0 <= t)) (PreH30 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH31 : (0 <= (t % ( 60 ) ))) (PreH32 : ((t % ( 60 ) ) < 60)) (PreH33 : (PeriodsOK arr )) (PreH34 : (CellsShaped cells )) (PreH35 : (TreeOK cells arr v lo hi )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (Array2.mixed_def (Znth v cells inhabitant) (t % ( 60 ) ) ) ”
).

Definition query_partial_solve_wit_1_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (t >= INT_MIN)) (PreH8 : (qr >= INT_MIN)) (PreH9 : (ql >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (v >= INT_MIN)) (PreH13 : (hi <= qr)) (PreH14 : (ql <= lo)) (PreH15 : (NodeFits v lo hi )) (PreH16 : (1 <= v)) (PreH17 : (v < 400020)) (PreH18 : (1 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi <= n)) (PreH21 : (n = ((@Zlength Z) (arr)))) (PreH22 : (1 <= n)) (PreH23 : (n <= 100000)) (PreH24 : (1 <= ql)) (PreH25 : (ql <= qr)) (PreH26 : (qr <= n)) (PreH27 : (lo <= qr)) (PreH28 : (ql <= hi)) (PreH29 : (0 <= t)) (PreH30 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH31 : (0 <= (t % ( 60 ) ))) (PreH32 : ((t % ( 60 ) ) < 60)) (PreH33 : (PeriodsOK arr )) (PreH34 : (CellsShaped cells )) (PreH35 : (TreeOK cells arr v lo hi )),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (Array2.mixed_def (Znth v cells inhabitant) (t % ( 60 ) ) ) ”
.

Definition query_partial_solve_wit_1_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (hi <= qr) ”
  &&  “ (ql <= lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  ((((( &( "seg" ) ) + (v * (60 * sizeof(INT)))) + ((t % ( 60 ) ) * sizeof(INT)))) # Int  |-> (Array2.mixed_val ((Znth v cells inhabitant)) ((t % ( 60 ) ))))
  **  (IntArray.mixed_missing_i (( &( "seg" ) ) + (v * (60 * sizeof(INT)))) (t % ( 60 ) ) 0 60 (Znth v cells inhabitant) )
  **  (IntArray2.mixed_missing_i ( &( "seg" ) ) v 0 400020 60 cells )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
.

Definition query_partial_solve_wit_1 := query_partial_solve_wit_1_pure -> query_partial_solve_wit_1_aux.

Definition query_partial_solve_wit_2_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi )) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Z) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : (0 <= t)) (PreH32 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH33 : (0 <= (t % ( 60 ) ))) (PreH34 : ((t % ( 60 ) ) < 60)) (PreH35 : (PeriodsOK arr )) (PreH36 : (CellsShaped cells )) (PreH37 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
).

Definition query_partial_solve_wit_2_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi )) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Z) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : (0 <= t)) (PreH32 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH33 : (0 <= (t % ( 60 ) ))) (PreH34 : ((t % ( 60 ) ) < 60)) (PreH35 : (PeriodsOK arr )) (PreH36 : (CellsShaped cells )) (PreH37 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_2_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi )) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Z) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : (0 <= t)) (PreH32 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH33 : (0 <= (t % ( 60 ) ))) (PreH34 : ((t % ( 60 ) ) < 60)) (PreH35 : (PeriodsOK arr )) (PreH36 : (CellsShaped cells )) (PreH37 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) ÷ 2 ) <= n) ”
.

Definition query_partial_solve_wit_2_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi )) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Z) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : (0 <= t)) (PreH32 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH33 : (0 <= (t % ( 60 ) ))) (PreH34 : ((t % ( 60 ) ) < 60)) (PreH35 : (PeriodsOK arr )) (PreH36 : (CellsShaped cells )) (PreH37 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
.

Definition query_partial_solve_wit_2_pure_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi )) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Z) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : (0 <= t)) (PreH32 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH33 : (0 <= (t % ( 60 ) ))) (PreH34 : ((t % ( 60 ) ) < 60)) (PreH35 : (PeriodsOK arr )) (PreH36 : (CellsShaped cells )) (PreH37 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_2_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi )) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Z) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : (0 <= t)) (PreH18 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH19 : (0 <= (t % ( 60 ) ))) (PreH20 : ((t % ( 60 ) ) < 60)) (PreH21 : (PeriodsOK arr )) (PreH22 : (CellsShaped cells )) (PreH23 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ (lo <= qr) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (qr <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (ql > lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_2 := query_partial_solve_wit_2_pure -> query_partial_solve_wit_2_aux.

Definition query_partial_solve_wit_3_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
).

Definition query_partial_solve_wit_3_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_3_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((lo + hi ) ÷ 2 ) <= n) ”
.

Definition query_partial_solve_wit_3_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
.

Definition query_partial_solve_wit_3_pure_split_goal_4 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_3_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (qr <= ((lo + hi ) ÷ 2 ))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ (lo <= qr) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (qr <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (hi > qr) ”
  &&  “ (ql <= lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_3 := query_partial_solve_wit_3_pure -> query_partial_solve_wit_3_aux.

Definition query_partial_solve_wit_4_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
).

Definition query_partial_solve_wit_4_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_4_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
.

Definition query_partial_solve_wit_4_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_4_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= qr) ”
  &&  “ (ql <= hi) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (ql > ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (ql > lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_4 := query_partial_solve_wit_4_pure -> query_partial_solve_wit_4_aux.

Definition query_partial_solve_wit_5_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
).

Definition query_partial_solve_wit_5_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_5_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
.

Definition query_partial_solve_wit_5_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql > ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_5_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql > ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= qr) ”
  &&  “ (ql <= hi) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (ql > ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (hi > qr) ”
  &&  “ (ql <= lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_5 := query_partial_solve_wit_5_pure -> query_partial_solve_wit_5_aux.

Definition query_partial_solve_wit_6_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
).

Definition query_partial_solve_wit_6_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_6_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
.

Definition query_partial_solve_wit_6_pure_split_goal_3 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi )) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Z) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : (0 <= t)) (PreH33 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH34 : (0 <= (t % ( 60 ) ))) (PreH35 : ((t % ( 60 ) ) < 60)) (PreH36 : (PeriodsOK arr )) (PreH37 : (CellsShaped cells )) (PreH38 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_6_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi )) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Z) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : (0 <= t)) (PreH19 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH20 : (0 <= (t % ( 60 ) ))) (PreH21 : ((t % ( 60 ) ) < 60)) (PreH22 : (PeriodsOK arr )) (PreH23 : (CellsShaped cells )) (PreH24 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ (lo <= qr) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (ql > lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_6 := query_partial_solve_wit_6_pure -> query_partial_solve_wit_6_aux.

Definition query_partial_solve_wit_7_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
).

Definition query_partial_solve_wit_7_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_7_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH15 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH16 : (qr > ((lo + hi ) ÷ 2 ))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi )) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Z) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : (0 <= t)) (PreH34 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH35 : (0 <= (t % ( 60 ) ))) (PreH36 : ((t % ( 60 ) ) < 60)) (PreH37 : (PeriodsOK arr )) (PreH38 : (CellsShaped cells )) (PreH39 : (TreeOK cells arr v lo hi )),
  ((( &( "mt" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
.

Definition query_partial_solve_wit_7_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z)  (PreH1 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH2 : (qr > ((lo + hi ) ÷ 2 ))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi )) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Z) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : (0 <= t)) (PreH20 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH21 : (0 <= (t % ( 60 ) ))) (PreH22 : ((t % ( 60 ) ) < 60)) (PreH23 : (PeriodsOK arr )) (PreH24 : (CellsShaped cells )) (PreH25 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (((lo + hi ) ÷ 2 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ (lo <= qr) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (0 <= t) ”
  &&  “ ((t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr (2 * v ) lo ((lo + hi ) ÷ 2 ) ) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (hi > qr) ”
  &&  “ (ql <= lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_7 := query_partial_solve_wit_7_pure -> query_partial_solve_wit_7_aux.

Definition query_partial_solve_wit_8_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi )) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Z) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : (0 <= t)) (PreH38 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH39 : (0 <= (t % ( 60 ) ))) (PreH40 : ((t % ( 60 ) ) < 60)) (PreH41 : (PeriodsOK arr )) (PreH42 : (CellsShaped cells )) (PreH43 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
).

Definition query_partial_solve_wit_8_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi )) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Z) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : (0 <= t)) (PreH38 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH39 : (0 <= (t % ( 60 ) ))) (PreH40 : ((t % ( 60 ) ) < 60)) (PreH41 : (PeriodsOK arr )) (PreH42 : (CellsShaped cells )) (PreH43 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_8_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi )) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Z) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : (0 <= t)) (PreH38 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH39 : (0 <= (t % ( 60 ) ))) (PreH40 : ((t % ( 60 ) ) < 60)) (PreH41 : (PeriodsOK arr )) (PreH42 : (CellsShaped cells )) (PreH43 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_8_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi )) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Z) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : (0 <= t)) (PreH22 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH23 : (0 <= (t % ( 60 ) ))) (PreH24 : ((t % ( 60 ) ) < 60)) (PreH25 : (PeriodsOK arr )) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= qr) ”
  &&  “ (ql <= hi) ”
  &&  “ (0 <= retval) ”
  &&  “ ((retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) )) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (ql > lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_8 := query_partial_solve_wit_8_pure -> query_partial_solve_wit_8_aux.

Definition query_partial_solve_wit_9_pure :=
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
) \/
(
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi )) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Z) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : (0 <= t)) (PreH39 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH40 : (0 <= (t % ( 60 ) ))) (PreH41 : ((t % ( 60 ) ) < 60)) (PreH42 : (PeriodsOK arr )) (PreH43 : (CellsShaped cells )) (PreH44 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
).

Definition query_partial_solve_wit_9_pure_split_goal_1 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi )) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Z) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : (0 <= t)) (PreH39 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH40 : (0 <= (t % ( 60 ) ))) (PreH41 : ((t % ( 60 ) ) < 60)) (PreH42 : (PeriodsOK arr )) (PreH43 : (CellsShaped cells )) (PreH44 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_9_pure_split_goal_2 :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (((lo + hi ) ÷ 2 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : (((lo + hi ) ÷ 2 ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH20 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH21 : (qr > ((lo + hi ) ÷ 2 ))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi )) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Z) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : (0 <= t)) (PreH39 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH40 : (0 <= (t % ( 60 ) ))) (PreH41 : ((t % ( 60 ) ) < 60)) (PreH42 : (PeriodsOK arr )) (PreH43 : (CellsShaped cells )) (PreH44 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  ((( &( "mt" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> ((lo + hi ) ÷ 2 ))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "ql" ) )) # Int  |-> ql)
  **  ((( &( "qr" ) )) # Int  |-> qr)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
.

Definition query_partial_solve_wit_9_aux :=
forall (cells: (@list (@list (@option Z)))) (arr: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z) (ql: Z) (qr: Z) (t: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) ))) (PreH4 : (ql <= ((lo + hi ) ÷ 2 ))) (PreH5 : (qr > ((lo + hi ) ÷ 2 ))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi )) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Z) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : (0 <= t)) (PreH23 : ((t + (2 * ((hi - lo ) + 1 ) ) ) <= 400000)) (PreH24 : (0 <= (t % ( 60 ) ))) (PreH25 : ((t % ( 60 ) ) < 60)) (PreH26 : (PeriodsOK arr )) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr v lo hi )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (hi <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= ql) ”
  &&  “ (ql <= qr) ”
  &&  “ (qr <= n) ”
  &&  “ ((((lo + hi ) ÷ 2 ) + 1 ) <= qr) ”
  &&  “ (ql <= hi) ”
  &&  “ (0 <= retval) ”
  &&  “ ((retval + (2 * ((hi - (((lo + hi ) ÷ 2 ) + 1 ) ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr ((2 * v ) + 1 ) (((lo + hi ) ÷ 2 ) + 1 ) hi ) ”
  &&  “ (retval = (cross ((QuerySlice (arr) (lo) (((lo + hi ) ÷ 2 )) (ql) (qr))) (t))) ”
  &&  “ (t <= retval) ”
  &&  “ (retval <= (t + (2 * ((((lo + hi ) ÷ 2 ) - lo ) + 1 ) ) )) ”
  &&  “ (ql <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (qr > ((lo + hi ) ÷ 2 )) ”
  &&  “ (hi > qr) ”
  &&  “ (ql <= lo) ”
  &&  “ (NodeFits v lo hi ) ”
  &&  “ (1 <= v) ”
  &&  “ (v < 400020) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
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
  &&  “ (0 <= (t % ( 60 ) )) ”
  &&  “ ((t % ( 60 ) ) < 60) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr v lo hi ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition query_partial_solve_wit_9 := query_partial_solve_wit_9_pure -> query_partial_solve_wit_9_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells0 )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Z) (kinds)))) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg ( &( "a_" ) ) 1 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth (i - 1 ) periods 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "a_" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg ( &( "a_" ) ) 1 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth (i - 1 ) periods 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "a_" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Z) (periods)) = n)) (PreH6 : (((@Zlength Z) (kinds)) = q)) (PreH7 : (((@Zlength Z) (xs)) = q)) (PreH8 : (((@Zlength Z) (ys)) = q)) (PreH9 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH11 : (PeriodsOK periods )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH14 : (CellsShaped cells0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Z) (periods)) = n)) (PreH6 : (((@Zlength Z) (kinds)) = q)) (PreH7 : (((@Zlength Z) (xs)) = q)) (PreH8 : (((@Zlength Z) (ys)) = q)) (PreH9 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH11 : (PeriodsOK periods )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH14 : (CellsShaped cells0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z)))) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 periods 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1 )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Z) (periods)) = n)) (PreH9 : (((@Zlength Z) (kinds)) = q)) (PreH10 : (((@Zlength Z) (xs)) = q)) (PreH11 : (((@Zlength Z) (ys)) = q)) (PreH12 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH14 : (PeriodsOK periods )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH17 : (CellsShaped cells0 )),
  ((( &( "nout" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z)))) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 periods 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1 )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Z) (periods)) = n)) (PreH9 : (((@Zlength Z) (kinds)) = q)) (PreH10 : (((@Zlength Z) (xs)) = q)) (PreH11 : (((@Zlength Z) (ys)) = q)) (PreH12 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH14 : (PeriodsOK periods )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH17 : (CellsShaped cells0 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nout" ) )) # Int  |-> 0)
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (i < q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (0 <= i)) (PreH16 : (i <= q)) (PreH17 : (0 <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH21 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH22 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH23 : (((@Zlength Z) (arr)) = n)) (PreH24 : (PeriodsOK arr )) (PreH25 : (((@Zlength Z) (answers)) = nout)) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr 1 1 n )) (PreH28 : (QueryStepsOK queries states i )) (PreH29 : (AnswersOK queries states answers i )),
  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (67 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 67) ”
.

Definition solver_safety_wit_9 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (((Znth i ys 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ys 0) - 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.full out (nout + 1 ) ((@app Z) (answers) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
|--
  “ ((nout + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nout + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.full out (nout + 1 ) ((@app Z) (answers) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.full out (nout + 1 ) ((@app Z) (answers) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> (nout + 1 ))
  **  (IntArray.seg a 1 (n + 1 ) periods )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.full out (nout + 1 ) ((@app Z) (answers) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> (nout + 1 ))
  **  (IntArray.seg a 1 (n + 1 ) periods )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells0 )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Z) (kinds)))) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
|--
  EX (copied: (@list Z))  (cells0_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (copied = (NodeSlice (periods) (1) ((1 - 1 )))) ”
  &&  “ (CellsShaped cells0_2 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 1 copied )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells0 )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Z) (kinds)))) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  TT && emp 
|--
  “ ((@nil Z) = (NodeSlice (periods) (1) ((1 - 1 )))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells0 )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Z) (kinds)))) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  ((@nil Z) = (NodeSlice (periods) (1) ((1 - 1 ))))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells0 )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Z) (kinds)))) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  (PeriodsOK periods )
.

Definition solver_entail_wit_2 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg ( &( "a_" ) ) 1 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth (i - 1 ) periods 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "a_" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  EX (copied_2: (@list Z))  (cells0_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (copied_2 = (NodeSlice (periods) (1) (((i + 1 ) - 1 )))) ”
  &&  “ (CellsShaped cells0_2 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (i + 1 ) copied_2 )
  **  (IntArray.undef_seg ( &( "a_" ) ) (i + 1 ) (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  TT && emp 
|--
  “ (((@app Z) (copied) (((@cons Z) ((Znth (i - 1 ) periods 0)) ((@nil Z))))) = (NodeSlice (periods) (1) (((i + 1 ) - 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (((@app Z) (copied) (((@cons Z) ((Znth (i - 1 ) periods 0)) ((@nil Z))))) = (NodeSlice (periods) (1) (((i + 1 ) - 1 ))))
.

Definition solver_entail_wit_3 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (IntArray.undef_seg ( &( "a_" ) ) i (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  EX (cells0_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (CellsShaped cells0_2 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  EX (cells0_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (CellsShaped cells0_2 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2 )
).

Definition solver_entail_wit_4 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z)))) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 periods 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1 )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Z) (periods)) = n)) (PreH9 : (((@Zlength Z) (kinds)) = q)) (PreH10 : (((@Zlength Z) (xs)) = q)) (PreH11 : (((@Zlength Z) (ys)) = q)) (PreH12 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH14 : (PeriodsOK periods )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH17 : (CellsShaped cells0 )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
|--
  EX (arr: (@list Z))  (states: (@list (@list Z)))  (answers: (@list Z))  (cells: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= q) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (AskCount (queries) (0))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (0 + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (0) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = 0) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states 0 ) ”
  &&  “ (AnswersOK queries states answers 0 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out 0 answers )
  **  (IntArray.undef_seg out 0 q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (cells0: (@list (@list (@option Z)))) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 periods 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1 )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Z) (periods)) = n)) (PreH9 : (((@Zlength Z) (kinds)) = q)) (PreH10 : (((@Zlength Z) (xs)) = q)) (PreH11 : (((@Zlength Z) (ys)) = q)) (PreH12 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH14 : (PeriodsOK periods )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH17 : (CellsShaped cells0 )),
  TT && emp 
|--
  EX (states: (@list (@list Z))) ,
  “ (periods = ((@Znth (@list Z)) (0) (states) ((@nil Z)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (kinds))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (AskCount (queries) (0))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (0 + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))) = ((@Zlength Z) (periods))) ”
  &&  “ (PeriodsOK ((@Znth (@list Z)) (0) (states) ((@nil Z))) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (TreeOK cells1 ((@Znth (@list Z)) (0) (states) ((@nil Z))) 1 1 ((@Zlength Z) (periods)) ) ”
  &&  “ (QueryStepsOK queries states 0 ) ”
  &&  “ (AnswersOK queries states (@nil Z) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_5_1 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1 )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
|--
  EX (arr_2: (@list Z))  (states_2: (@list (@list Z)))  (answers_2: (@list Z))  (cells_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= (i + 1 )) ”
  &&  “ (nout = (AskCount (queries) ((i + 1 )))) ”
  &&  “ (((@Zlength (@list Z)) (states_2)) = ((i + 1 ) + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states_2) ((@nil Z))) = periods) ”
  &&  “ (arr_2 = ((@Znth (@list Z)) ((i + 1 )) (states_2) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr_2)) = n) ”
  &&  “ (PeriodsOK arr_2 ) ”
  &&  “ (((@Zlength Z) (answers_2)) = nout) ”
  &&  “ (CellsShaped cells_2 ) ”
  &&  “ (TreeOK cells_2 arr_2 1 1 n ) ”
  &&  “ (QueryStepsOK queries states_2 (i + 1 ) ) ”
  &&  “ (AnswersOK queries states_2 answers_2 (i + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers_2 )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr_2 )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  TT && emp 
|--
  “ (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (((@Znth (@list Z)) (i) (states) ((@nil Z))))) = ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (kinds))) ”
  &&  “ ((AskCount (queries) (i)) <= (i + 1 )) ”
  &&  “ ((AskCount (queries) (i)) = (AskCount (queries) ((i + 1 )))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = ((i + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))) = ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ”
  &&  “ (PeriodsOK ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) ) ”
  &&  “ (TreeOK cells1 ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) 1 1 ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))) ) ”
  &&  “ (QueryStepsOK queries states (i + 1 ) ) ”
  &&  “ (AnswersOK queries states answers (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (((@Znth (@list Z)) (i) (states) ((@nil Z))))) = ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (0 <= (i + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_3 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  ((i + 1 ) <= ((@Zlength Z) (kinds)))
.

Definition solver_entail_wit_5_1_split_goal_4 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  ((AskCount (queries) (i)) <= (i + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_5 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  ((AskCount (queries) (i)) = (AskCount (queries) ((i + 1 ))))
.

Definition solver_entail_wit_5_1_split_goal_6 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Zlength (@list Z)) (states)) = ((i + 1 ) + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_7 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Zlength Z) (((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))) = ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))))
.

Definition solver_entail_wit_5_1_split_goal_8 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (PeriodsOK ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) )
.

Definition solver_entail_wit_5_1_split_goal_9 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (TreeOK cells1 ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) 1 1 ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))) )
.

Definition solver_entail_wit_5_1_split_goal_10 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (QueryStepsOK queries states (i + 1 ) )
.

Definition solver_entail_wit_5_1_split_goal_11 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (cells1: (@list (@list (@option Z))))  (PreH1 : (CellsShaped cells1 )) (PreH2 : (TreeOK cells1 ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n )) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1 )) (PreH4 : ((Znth i kinds 0) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (AnswersOK queries states answers (i + 1 ) )
.

Definition solver_entail_wit_5_2 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.full out (nout + 1 ) ((@app Z) (answers) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
|--
  EX (arr_2: (@list Z))  (states_2: (@list (@list Z)))  (answers_2: (@list Z))  (cells_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= q) ”
  &&  “ (0 <= (nout + 1 )) ”
  &&  “ ((nout + 1 ) <= (i + 1 )) ”
  &&  “ ((nout + 1 ) = (AskCount (queries) ((i + 1 )))) ”
  &&  “ (((@Zlength (@list Z)) (states_2)) = ((i + 1 ) + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states_2) ((@nil Z))) = periods) ”
  &&  “ (arr_2 = ((@Znth (@list Z)) ((i + 1 )) (states_2) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr_2)) = n) ”
  &&  “ (PeriodsOK arr_2 ) ”
  &&  “ (((@Zlength Z) (answers_2)) = (nout + 1 )) ”
  &&  “ (CellsShaped cells_2 ) ”
  &&  “ (TreeOK cells_2 arr_2 1 1 n ) ”
  &&  “ (QueryStepsOK queries states_2 (i + 1 ) ) ”
  &&  “ (AnswersOK queries states_2 answers_2 (i + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out (nout + 1 ) answers_2 )
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr_2 )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  TT && emp 
|--
  “ (((@Znth (@list Z)) (i) (states) ((@nil Z))) = ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (kinds))) ”
  &&  “ (0 <= ((AskCount (queries) (i)) + 1 )) ”
  &&  “ (((AskCount (queries) (i)) + 1 ) <= (i + 1 )) ”
  &&  “ (((AskCount (queries) (i)) + 1 ) = (AskCount (queries) ((i + 1 )))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = ((i + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))) = ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ”
  &&  “ (PeriodsOK ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (answers) (((@cons Z) ((cross ((QuerySlice (((@Znth (@list Z)) (i) (states) ((@nil Z)))) (1) (((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0))) ((@nil Z))))))) = ((AskCount (queries) (i)) + 1 )) ”
  &&  “ (TreeOK cells ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) 1 1 ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))) ) ”
  &&  “ (QueryStepsOK queries states (i + 1 ) ) ”
  &&  “ (AnswersOK queries states ((@app Z) (answers) (((@cons Z) ((cross ((QuerySlice (((@Znth (@list Z)) (i) (states) ((@nil Z)))) (1) (((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0))) ((@nil Z))))) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Znth (@list Z)) (i) (states) ((@nil Z))) = ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))
.

Definition solver_entail_wit_5_2_split_goal_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (0 <= (i + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_3 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  ((i + 1 ) <= ((@Zlength Z) (kinds)))
.

Definition solver_entail_wit_5_2_split_goal_4 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (0 <= ((AskCount (queries) (i)) + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_5 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((AskCount (queries) (i)) + 1 ) <= (i + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_6 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((AskCount (queries) (i)) + 1 ) = (AskCount (queries) ((i + 1 ))))
.

Definition solver_entail_wit_5_2_split_goal_7 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Zlength (@list Z)) (states)) = ((i + 1 ) + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_8 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Zlength Z) (((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))))) = ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))))
.

Definition solver_entail_wit_5_2_split_goal_9 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (PeriodsOK ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) )
.

Definition solver_entail_wit_5_2_split_goal_10 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (((@Zlength Z) (((@app Z) (answers) (((@cons Z) ((cross ((QuerySlice (((@Znth (@list Z)) (i) (states) ((@nil Z)))) (1) (((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0))) ((@nil Z))))))) = ((AskCount (queries) (i)) + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_11 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (TreeOK cells ((@Znth (@list Z)) ((i + 1 )) (states) ((@nil Z))) 1 1 ((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z))))) )
.

Definition solver_entail_wit_5_2_split_goal_12 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (QueryStepsOK queries states (i + 1 ) )
.

Definition solver_entail_wit_5_2_split_goal_13 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (AnswersOK queries states ((@app Z) (answers) (((@cons Z) ((cross ((QuerySlice (((@Znth (@list Z)) (i) (states) ((@nil Z)))) (1) (((@Zlength Z) (((@Znth (@list Z)) (0) (states) ((@nil Z)))))) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0))) ((@nil Z))))) (i + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (0 <= i)) (PreH16 : (i <= q)) (PreH17 : (0 <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH21 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH22 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH23 : (((@Zlength Z) (arr)) = n)) (PreH24 : (PeriodsOK arr )) (PreH25 : (((@Zlength Z) (answers)) = nout)) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr 1 1 n )) (PreH28 : (QueryStepsOK queries states i )) (PreH29 : (AnswersOK queries states answers i )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  EX (answers_2: (@list Z))  (cells_2: (@list (@list (@option Z)))) ,
  “ (Spec periods queries answers_2 ) ”
  &&  “ (nout = ((@Zlength Z) (answers_2))) ”
  &&  “ (((@Zlength (@list (@option Z))) (cells_2)) = 400020) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < 400020)) -> (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i_2) (cells_2) ((@nil (@option Z)))))) = 60)) ”
  &&  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers_2 )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1 ) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2 )
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (q: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (0 <= i)) (PreH16 : (i <= q)) (PreH17 : (0 <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH21 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH22 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH23 : (((@Zlength Z) (arr)) = n)) (PreH24 : (PeriodsOK arr )) (PreH25 : (((@Zlength Z) (answers)) = nout)) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr 1 1 n )) (PreH28 : (QueryStepsOK queries states i )) (PreH29 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  EX (cells_2: (@list (@list (@option Z)))) ,
  “ (Spec periods queries answers ) ”
  &&  “ (nout = ((@Zlength Z) (answers))) ”
  &&  “ (((@Zlength (@list (@option Z))) (cells_2)) = 400020) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < 400020)) -> (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i_2) (cells_2) ((@nil (@option Z)))))) = 60)) ”
  &&  (IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1 ) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2 )
).

Definition solver_partial_solve_wit_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (periods)))) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (q = ((@Zlength Z) (kinds)))) (PreH7 : (((@Zlength Z) (xs)) = q)) (PreH8 : (((@Zlength Z) (ys)) = q)) (PreH9 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i periods 0)) /\ ((Znth i periods 0) <= 6)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < q)) -> (((@Znth ((Z * Z) * Z)) (i) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i kinds 0)) ((Znth i xs 0)))) ((Znth i ys 0)))))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((((Znth i kinds 0) = 65) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) < (Znth i ys 0))) /\ ((Znth i ys 0) <= (n + 1 ))) \/ ((((((Znth i kinds 0) = 67) /\ (1 <= (Znth i xs 0))) /\ ((Znth i xs 0) <= n)) /\ (2 <= (Znth i ys 0))) /\ ((Znth i ys 0) <= 6))))),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
  **  (IntArray2.undef_full ( &( "seg" ) ) 400020 60 )
|--
  “ (1 <= n) ”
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
  &&  (IntArray2.undef_full ( &( "seg" ) ) 400020 60 )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (IntArray.undef_seg ( &( "a_" ) ) i (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (i <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (copied = (NodeSlice (periods) (1) ((i - 1 )))) ”
  &&  “ (CellsShaped cells0 ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) periods 0))
  **  (IntArray.missing_i a i 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (IntArray.undef_seg ( &( "a_" ) ) i (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
.

Definition solver_partial_solve_wit_3 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (copied: (@list Z)) (cells0: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1 ))))) (PreH18 : (CellsShaped cells0 )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (IntArray.undef_seg ( &( "a_" ) ) i (n + 1 ) )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (i <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (copied = (NodeSlice (periods) (1) ((i - 1 )))) ”
  &&  “ (CellsShaped cells0 ) ”
  &&  (((( &( "a_" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "a_" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 i copied )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
.

Definition solver_partial_solve_wit_4_pure :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Z) (periods)) = n)) (PreH6 : (((@Zlength Z) (kinds)) = q)) (PreH7 : (((@Zlength Z) (xs)) = q)) (PreH8 : (((@Zlength Z) (ys)) = q)) (PreH9 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH11 : (PeriodsOK periods )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH14 : (CellsShaped cells0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (NodeFits 1 1 n ) ”
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (q <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= q)) (PreH8 : (q <= 100000)) (PreH9 : (((@Zlength Z) (periods)) = n)) (PreH10 : (((@Zlength Z) (kinds)) = q)) (PreH11 : (((@Zlength Z) (xs)) = q)) (PreH12 : (((@Zlength Z) (ys)) = q)) (PreH13 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH15 : (PeriodsOK periods )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH18 : (CellsShaped cells0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (NodeFits 1 1 n ) ”
).

Definition solver_partial_solve_wit_4_pure_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (q <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= q)) (PreH8 : (q <= 100000)) (PreH9 : (((@Zlength Z) (periods)) = n)) (PreH10 : (((@Zlength Z) (kinds)) = q)) (PreH11 : (((@Zlength Z) (xs)) = q)) (PreH12 : (((@Zlength Z) (ys)) = q)) (PreH13 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH15 : (PeriodsOK periods )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH18 : (CellsShaped cells0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (NodeFits 1 1 n ) ”
.

Definition solver_partial_solve_wit_4_aux :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (cells0: (@list (@list (@option Z))))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Z) (periods)) = n)) (PreH6 : (((@Zlength Z) (kinds)) = q)) (PreH7 : (((@Zlength Z) (xs)) = q)) (PreH8 : (((@Zlength Z) (ys)) = q)) (PreH9 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH11 : (PeriodsOK periods )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH14 : (CellsShaped cells0 )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
|--
  “ (NodeFits 1 1 n ) ”
  &&  “ (n <= n) ”
  &&  “ (n = ((@Zlength Z) (periods))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ (CellsShaped cells0 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (CellsShaped cells0 ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) periods )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.undef_full out q )
.

Definition solver_partial_solve_wit_4 := solver_partial_solve_wit_4_pure -> solver_partial_solve_wit_4_aux.

Definition solver_partial_solve_wit_5 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (i < q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Z) (periods)) = n)) (PreH7 : (((@Zlength Z) (kinds)) = q)) (PreH8 : (((@Zlength Z) (xs)) = q)) (PreH9 : (((@Zlength Z) (ys)) = q)) (PreH10 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH12 : (PeriodsOK periods )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH15 : (0 <= i)) (PreH16 : (i <= q)) (PreH17 : (0 <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH21 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH22 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH23 : (((@Zlength Z) (arr)) = n)) (PreH24 : (PeriodsOK arr )) (PreH25 : (((@Zlength Z) (answers)) = nout)) (PreH26 : (CellsShaped cells )) (PreH27 : (TreeOK cells arr 1 1 n )) (PreH28 : (QueryStepsOK queries states i )) (PreH29 : (AnswersOK queries states answers i )),
  (IntArray.seg a 1 (n + 1 ) periods )
  **  (CharArray.full type q kinds )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((type + (i * sizeof(CHAR)))) # Char  |-> (Znth i kinds 0))
  **  (CharArray.missing_i type i 0 q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_6 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) = 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((qx + (i * sizeof(INT)))) # Int  |-> (Znth i xs 0))
  **  (IntArray.missing_i qx i 0 q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_7 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) = 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((qy + (i * sizeof(INT)))) # Int  |-> (Znth i ys 0))
  **  (IntArray.missing_i qy i 0 q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_8 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) = 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((( &( "a_" ) ) + ((Znth i xs 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "a_" ) ) (Znth i xs 0) 1 (n + 1 ) arr )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_9 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) = 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((qx + (i * sizeof(INT)))) # Int  |-> (Znth i xs 0))
  **  (IntArray.missing_i qx i 0 q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_10_pure :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 ((@Zlength Z) (periods)) (Znth i xs 0) ) ”
  &&  “ (PeriodsOK ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) ) ”
  &&  “ ((Znth i xs 0) <= ((@Zlength Z) (periods))) ”
  &&  “ (((@Zlength Z) (periods)) = ((@Zlength Z) (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr))))) ”
  &&  “ (NodeFits 1 1 ((@Zlength Z) (periods)) ) ”
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
  &&  “ (n = ((@Zlength Z) (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr))))) ”
  &&  “ (PeriodsOK ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) ) ”
  &&  “ (TreeStaleAt cells ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n (Znth i xs 0) ) ”
).

Definition solver_partial_solve_wit_10_pure_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
.

Definition solver_partial_solve_wit_10_pure_split_goal_2 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (n = ((@Zlength Z) (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr))))) ”
.

Definition solver_partial_solve_wit_10_pure_split_goal_3 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (PeriodsOK ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) ) ”
.

Definition solver_partial_solve_wit_10_pure_split_goal_4 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (TreeStaleAt cells ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n (Znth i xs 0) ) ”
.

Definition solver_partial_solve_wit_10_aux :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
  &&  “ (n <= n) ”
  &&  “ (n = ((@Zlength Z) (((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr))))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) <= n) ”
  &&  “ (PeriodsOK ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeStaleAt cells ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) 1 1 n (Znth i xs 0) ) ”
  &&  “ ((Znth i kinds 0) = 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i xs 0) - 1 )) ((Znth i ys 0)) (arr)) )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
.

Definition solver_partial_solve_wit_10 := solver_partial_solve_wit_10_pure -> solver_partial_solve_wit_10_aux.

Definition solver_partial_solve_wit_11 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qx q xs )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) <> 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((qx + (i * sizeof(INT)))) # Int  |-> (Znth i xs 0))
  **  (IntArray.missing_i qx i 0 q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_12 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full qy q ys )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((Znth i kinds 0) <> 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((qy + (i * sizeof(INT)))) # Int  |-> (Znth i ys 0))
  **  (IntArray.missing_i qy i 0 q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
.

Definition solver_partial_solve_wit_13_pure :=
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ ((0 + (2 * ((((@Zlength Z) (periods)) - 1 ) + 1 ) ) ) <= 400000) ”
  &&  “ ((Znth i xs 0) <= ((@Zlength Z) (periods))) ”
  &&  “ (((Znth i ys 0) - 1 ) <= ((@Zlength Z) (periods))) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (NodeFits 1 1 ((@Zlength Z) (periods)) ) ”
) \/
(
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) <> 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
).

Definition solver_partial_solve_wit_13_pure_split_goal_1 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds 0) <> 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Z) (periods)) = n)) (PreH16 : (((@Zlength Z) (kinds)) = q)) (PreH17 : (((@Zlength Z) (xs)) = q)) (PreH18 : (((@Zlength Z) (ys)) = q)) (PreH19 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH21 : (PeriodsOK periods )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH24 : (0 <= i)) (PreH25 : (i <= q)) (PreH26 : (0 <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH30 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH31 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH32 : (((@Zlength Z) (arr)) = n)) (PreH33 : (PeriodsOK arr )) (PreH34 : (((@Zlength Z) (answers)) = nout)) (PreH35 : (CellsShaped cells )) (PreH36 : (TreeOK cells arr 1 1 n )) (PreH37 : (QueryStepsOK queries states i )) (PreH38 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "type" ) )) # Ptr  |-> type)
  **  ((( &( "qx" ) )) # Ptr  |-> qx)
  **  ((( &( "qy" ) )) # Ptr  |-> qy)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nout" ) )) # Int  |-> nout)
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
.

Definition solver_partial_solve_wit_13_aux :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z)  (PreH1 : ((Znth i kinds 0) <> 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Z) (periods)) = n)) (PreH8 : (((@Zlength Z) (kinds)) = q)) (PreH9 : (((@Zlength Z) (xs)) = q)) (PreH10 : (((@Zlength Z) (ys)) = q)) (PreH11 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH13 : (PeriodsOK periods )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH16 : (0 <= i)) (PreH17 : (i <= q)) (PreH18 : (0 <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH22 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH23 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH24 : (((@Zlength Z) (arr)) = n)) (PreH25 : (PeriodsOK arr )) (PreH26 : (((@Zlength Z) (answers)) = nout)) (PreH27 : (CellsShaped cells )) (PreH28 : (TreeOK cells arr 1 1 n )) (PreH29 : (QueryStepsOK queries states i )) (PreH30 : (AnswersOK queries states answers i )),
  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
|--
  “ (NodeFits 1 1 n ) ”
  &&  “ (n <= n) ”
  &&  “ (n = ((@Zlength Z) (arr))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) <= ((Znth i ys 0) - 1 )) ”
  &&  “ (((Znth i ys 0) - 1 ) <= n) ”
  &&  “ (1 <= ((Znth i ys 0) - 1 )) ”
  &&  “ ((Znth i xs 0) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + (2 * ((n - 1 ) + 1 ) ) ) <= 400000) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ ((Znth i kinds 0) <> 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
.

Definition solver_partial_solve_wit_13 := solver_partial_solve_wit_13_pure -> solver_partial_solve_wit_13_aux.

Definition solver_partial_solve_wit_14 :=
forall (periods: (@list Z)) (kinds: (@list Z)) (xs: (@list Z)) (ys: (@list Z)) (queries: (@list ((Z * Z) * Z))) (n: Z) (a: Z) (q: Z) (type: Z) (qx: Z) (qy: Z) (out: Z) (arr: (@list Z)) (states: (@list (@list Z))) (answers: (@list Z)) (cells: (@list (@list (@option Z)))) (i: Z) (nout: Z) (retval: Z)  (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) ))) (PreH4 : ((Znth i kinds 0) <> 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Z) (periods)) = n)) (PreH11 : (((@Zlength Z) (kinds)) = q)) (PreH12 : (((@Zlength Z) (xs)) = q)) (PreH13 : (((@Zlength Z) (ys)) = q)) (PreH14 : (((@Zlength ((Z * Z) * Z)) (queries)) = q)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6)))) (PreH16 : (PeriodsOK periods )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0)))))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6))))) (PreH19 : (0 <= i)) (PreH20 : (i <= q)) (PreH21 : (0 <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (@list Z)) (states)) = (i + 1 ))) (PreH25 : (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods)) (PreH26 : (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z))))) (PreH27 : (((@Zlength Z) (arr)) = n)) (PreH28 : (PeriodsOK arr )) (PreH29 : (((@Zlength Z) (answers)) = nout)) (PreH30 : (CellsShaped cells )) (PreH31 : (TreeOK cells arr 1 1 n )) (PreH32 : (QueryStepsOK queries states i )) (PreH33 : (AnswersOK queries states answers i )),
  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
  **  (IntArray.undef_seg out nout q )
|--
  “ (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs 0)) (((Znth i ys 0) - 1 )))) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (0 + (2 * ((n - 1 ) + 1 ) ) )) ”
  &&  “ ((Znth i kinds 0) <> 67) ”
  &&  “ (i < q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 100000) ”
  &&  “ (((@Zlength Z) (periods)) = n) ”
  &&  “ (((@Zlength Z) (kinds)) = q) ”
  &&  “ (((@Zlength Z) (xs)) = q) ”
  &&  “ (((@Zlength Z) (ys)) = q) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (queries)) = q) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j periods 0)) /\ ((Znth j periods 0) <= 6))) ”
  &&  “ (PeriodsOK periods ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> (((@Znth ((Z * Z) * Z)) (j) (queries) (((@pair (Z * Z) Z) (((@pair Z Z) (0) (0))) (0)))) = ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth j kinds 0)) ((Znth j xs 0)))) ((Znth j ys 0))))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < q)) -> ((((((Znth j kinds 0) = 65) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) < (Znth j ys 0))) /\ ((Znth j ys 0) <= (n + 1 ))) \/ ((((((Znth j kinds 0) = 67) /\ (1 <= (Znth j xs 0))) /\ ((Znth j xs 0) <= n)) /\ (2 <= (Znth j ys 0))) /\ ((Znth j ys 0) <= 6)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (0 <= nout) ”
  &&  “ (nout <= i) ”
  &&  “ (nout = (AskCount (queries) (i))) ”
  &&  “ (((@Zlength (@list Z)) (states)) = (i + 1 )) ”
  &&  “ (((@Znth (@list Z)) (0) (states) ((@nil Z))) = periods) ”
  &&  “ (arr = ((@Znth (@list Z)) (i) (states) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (arr)) = n) ”
  &&  “ (PeriodsOK arr ) ”
  &&  “ (((@Zlength Z) (answers)) = nout) ”
  &&  “ (CellsShaped cells ) ”
  &&  “ (TreeOK cells arr 1 1 n ) ”
  &&  “ (QueryStepsOK queries states i ) ”
  &&  “ (AnswersOK queries states answers i ) ”
  &&  (((out + (nout * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (nout + 1 ) q )
  **  (IntArray.seg ( &( "a_" ) ) 1 (n + 1 ) arr )
  **  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells )
  **  (IntArray.full qy q ys )
  **  (IntArray.full qx q xs )
  **  (CharArray.full type q kinds )
  **  (IntArray.seg a 1 (n + 1 ) periods )
  **  (IntArray.full out nout answers )
.

Definition solver_which_implies_wit_1 :=
(
  (IntArray2.undef_full ( &( "seg" ) ) 400020 60 )
|--
  EX (cells0: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells0 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
) \/
(
  (IntArray2.undef_full ( &( "seg" ) ) 400020 60 )
|--
  EX (cells0: (@list (@list (@option Z)))) ,
  “ (CellsShaped cells0 ) ”
  &&  (IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0 )
).

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_pull_safety_wit_1 : pull_safety_wit_1.
Axiom proof_of_pull_safety_wit_2 : pull_safety_wit_2.
Axiom proof_of_pull_safety_wit_3 : pull_safety_wit_3.
Axiom proof_of_pull_safety_wit_4 : pull_safety_wit_4.
Axiom proof_of_pull_safety_wit_5 : pull_safety_wit_5.
Axiom proof_of_pull_safety_wit_6 : pull_safety_wit_6.
Axiom proof_of_pull_safety_wit_7 : pull_safety_wit_7.
Axiom proof_of_pull_safety_wit_8 : pull_safety_wit_8.
Axiom proof_of_pull_safety_wit_9 : pull_safety_wit_9.
Axiom proof_of_pull_safety_wit_10 : pull_safety_wit_10.
Axiom proof_of_pull_safety_wit_11 : pull_safety_wit_11.
Axiom proof_of_pull_safety_wit_12 : pull_safety_wit_12.
Axiom proof_of_pull_safety_wit_13 : pull_safety_wit_13.
Axiom proof_of_pull_safety_wit_14 : pull_safety_wit_14.
Axiom proof_of_pull_entail_wit_1 : pull_entail_wit_1.
Axiom proof_of_pull_entail_wit_2 : pull_entail_wit_2.
Axiom proof_of_pull_entail_wit_3 : pull_entail_wit_3.
Axiom proof_of_pull_return_wit_1 : pull_return_wit_1.
Axiom proof_of_pull_partial_solve_wit_1_pure : pull_partial_solve_wit_1_pure.
Axiom proof_of_pull_partial_solve_wit_1 : pull_partial_solve_wit_1.
Axiom proof_of_pull_partial_solve_wit_2_pure : pull_partial_solve_wit_2_pure.
Axiom proof_of_pull_partial_solve_wit_2 : pull_partial_solve_wit_2.
Axiom proof_of_pull_partial_solve_wit_3 : pull_partial_solve_wit_3.
Axiom proof_of_build_safety_wit_1 : build_safety_wit_1.
Axiom proof_of_build_safety_wit_2 : build_safety_wit_2.
Axiom proof_of_build_safety_wit_3 : build_safety_wit_3.
Axiom proof_of_build_safety_wit_4 : build_safety_wit_4.
Axiom proof_of_build_safety_wit_5 : build_safety_wit_5.
Axiom proof_of_build_safety_wit_6 : build_safety_wit_6.
Axiom proof_of_build_safety_wit_7 : build_safety_wit_7.
Axiom proof_of_build_safety_wit_8 : build_safety_wit_8.
Axiom proof_of_build_safety_wit_9 : build_safety_wit_9.
Axiom proof_of_build_safety_wit_10 : build_safety_wit_10.
Axiom proof_of_build_safety_wit_11 : build_safety_wit_11.
Axiom proof_of_build_safety_wit_12 : build_safety_wit_12.
Axiom proof_of_build_safety_wit_13 : build_safety_wit_13.
Axiom proof_of_build_safety_wit_14 : build_safety_wit_14.
Axiom proof_of_build_safety_wit_15 : build_safety_wit_15.
Axiom proof_of_build_safety_wit_16 : build_safety_wit_16.
Axiom proof_of_build_safety_wit_17 : build_safety_wit_17.
Axiom proof_of_build_safety_wit_18 : build_safety_wit_18.
Axiom proof_of_build_safety_wit_19 : build_safety_wit_19.
Axiom proof_of_build_safety_wit_20 : build_safety_wit_20.
Axiom proof_of_build_safety_wit_21 : build_safety_wit_21.
Axiom proof_of_build_entail_wit_1 : build_entail_wit_1.
Axiom proof_of_build_entail_wit_2_1 : build_entail_wit_2_1.
Axiom proof_of_build_entail_wit_2_2 : build_entail_wit_2_2.
Axiom proof_of_build_entail_wit_3 : build_entail_wit_3.
Axiom proof_of_build_return_wit_1 : build_return_wit_1.
Axiom proof_of_build_return_wit_2 : build_return_wit_2.
Axiom proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1.
Axiom proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2.
Axiom proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3.
Axiom proof_of_build_partial_solve_wit_4_pure : build_partial_solve_wit_4_pure.
Axiom proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4.
Axiom proof_of_build_partial_solve_wit_5_pure : build_partial_solve_wit_5_pure.
Axiom proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5.
Axiom proof_of_build_partial_solve_wit_6_pure : build_partial_solve_wit_6_pure.
Axiom proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6.
Axiom proof_of_update_safety_wit_1 : update_safety_wit_1.
Axiom proof_of_update_safety_wit_2 : update_safety_wit_2.
Axiom proof_of_update_safety_wit_3 : update_safety_wit_3.
Axiom proof_of_update_safety_wit_4 : update_safety_wit_4.
Axiom proof_of_update_safety_wit_5 : update_safety_wit_5.
Axiom proof_of_update_safety_wit_6 : update_safety_wit_6.
Axiom proof_of_update_safety_wit_7 : update_safety_wit_7.
Axiom proof_of_update_safety_wit_8 : update_safety_wit_8.
Axiom proof_of_update_safety_wit_9 : update_safety_wit_9.
Axiom proof_of_update_safety_wit_10 : update_safety_wit_10.
Axiom proof_of_update_safety_wit_11 : update_safety_wit_11.
Axiom proof_of_update_safety_wit_12 : update_safety_wit_12.
Axiom proof_of_update_safety_wit_13 : update_safety_wit_13.
Axiom proof_of_update_safety_wit_14 : update_safety_wit_14.
Axiom proof_of_update_safety_wit_15 : update_safety_wit_15.
Axiom proof_of_update_safety_wit_16 : update_safety_wit_16.
Axiom proof_of_update_safety_wit_17 : update_safety_wit_17.
Axiom proof_of_update_safety_wit_18 : update_safety_wit_18.
Axiom proof_of_update_safety_wit_19 : update_safety_wit_19.
Axiom proof_of_update_safety_wit_20 : update_safety_wit_20.
Axiom proof_of_update_safety_wit_21 : update_safety_wit_21.
Axiom proof_of_update_entail_wit_1 : update_entail_wit_1.
Axiom proof_of_update_entail_wit_2_1 : update_entail_wit_2_1.
Axiom proof_of_update_entail_wit_2_2 : update_entail_wit_2_2.
Axiom proof_of_update_entail_wit_3_1 : update_entail_wit_3_1.
Axiom proof_of_update_entail_wit_3_2 : update_entail_wit_3_2.
Axiom proof_of_update_return_wit_1 : update_return_wit_1.
Axiom proof_of_update_return_wit_2 : update_return_wit_2.
Axiom proof_of_update_partial_solve_wit_1 : update_partial_solve_wit_1.
Axiom proof_of_update_partial_solve_wit_2 : update_partial_solve_wit_2.
Axiom proof_of_update_partial_solve_wit_3 : update_partial_solve_wit_3.
Axiom proof_of_update_partial_solve_wit_4_pure : update_partial_solve_wit_4_pure.
Axiom proof_of_update_partial_solve_wit_4 : update_partial_solve_wit_4.
Axiom proof_of_update_partial_solve_wit_5_pure : update_partial_solve_wit_5_pure.
Axiom proof_of_update_partial_solve_wit_5 : update_partial_solve_wit_5.
Axiom proof_of_update_partial_solve_wit_6_pure : update_partial_solve_wit_6_pure.
Axiom proof_of_update_partial_solve_wit_6 : update_partial_solve_wit_6.
Axiom proof_of_query_safety_wit_1 : query_safety_wit_1.
Axiom proof_of_query_safety_wit_2 : query_safety_wit_2.
Axiom proof_of_query_safety_wit_3 : query_safety_wit_3.
Axiom proof_of_query_safety_wit_4 : query_safety_wit_4.
Axiom proof_of_query_safety_wit_5 : query_safety_wit_5.
Axiom proof_of_query_safety_wit_6 : query_safety_wit_6.
Axiom proof_of_query_safety_wit_7 : query_safety_wit_7.
Axiom proof_of_query_safety_wit_8 : query_safety_wit_8.
Axiom proof_of_query_safety_wit_9 : query_safety_wit_9.
Axiom proof_of_query_safety_wit_10 : query_safety_wit_10.
Axiom proof_of_query_safety_wit_11 : query_safety_wit_11.
Axiom proof_of_query_safety_wit_12 : query_safety_wit_12.
Axiom proof_of_query_safety_wit_13 : query_safety_wit_13.
Axiom proof_of_query_safety_wit_14 : query_safety_wit_14.
Axiom proof_of_query_safety_wit_15 : query_safety_wit_15.
Axiom proof_of_query_safety_wit_16 : query_safety_wit_16.
Axiom proof_of_query_safety_wit_17 : query_safety_wit_17.
Axiom proof_of_query_safety_wit_18 : query_safety_wit_18.
Axiom proof_of_query_safety_wit_19 : query_safety_wit_19.
Axiom proof_of_query_safety_wit_20 : query_safety_wit_20.
Axiom proof_of_query_safety_wit_21 : query_safety_wit_21.
Axiom proof_of_query_safety_wit_22 : query_safety_wit_22.
Axiom proof_of_query_safety_wit_23 : query_safety_wit_23.
Axiom proof_of_query_safety_wit_24 : query_safety_wit_24.
Axiom proof_of_query_safety_wit_25 : query_safety_wit_25.
Axiom proof_of_query_safety_wit_26 : query_safety_wit_26.
Axiom proof_of_query_safety_wit_27 : query_safety_wit_27.
Axiom proof_of_query_safety_wit_28 : query_safety_wit_28.
Axiom proof_of_query_safety_wit_29 : query_safety_wit_29.
Axiom proof_of_query_safety_wit_30 : query_safety_wit_30.
Axiom proof_of_query_safety_wit_31 : query_safety_wit_31.
Axiom proof_of_query_safety_wit_32 : query_safety_wit_32.
Axiom proof_of_query_safety_wit_33 : query_safety_wit_33.
Axiom proof_of_query_safety_wit_34 : query_safety_wit_34.
Axiom proof_of_query_safety_wit_35 : query_safety_wit_35.
Axiom proof_of_query_safety_wit_36 : query_safety_wit_36.
Axiom proof_of_query_safety_wit_37 : query_safety_wit_37.
Axiom proof_of_query_safety_wit_38 : query_safety_wit_38.
Axiom proof_of_query_safety_wit_39 : query_safety_wit_39.
Axiom proof_of_query_safety_wit_40 : query_safety_wit_40.
Axiom proof_of_query_safety_wit_41 : query_safety_wit_41.
Axiom proof_of_query_entail_wit_1 : query_entail_wit_1.
Axiom proof_of_query_return_wit_1 : query_return_wit_1.
Axiom proof_of_query_return_wit_2 : query_return_wit_2.
Axiom proof_of_query_return_wit_3 : query_return_wit_3.
Axiom proof_of_query_return_wit_4 : query_return_wit_4.
Axiom proof_of_query_return_wit_5 : query_return_wit_5.
Axiom proof_of_query_return_wit_6 : query_return_wit_6.
Axiom proof_of_query_return_wit_7 : query_return_wit_7.
Axiom proof_of_query_partial_solve_wit_1_pure : query_partial_solve_wit_1_pure.
Axiom proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1.
Axiom proof_of_query_partial_solve_wit_2_pure : query_partial_solve_wit_2_pure.
Axiom proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2.
Axiom proof_of_query_partial_solve_wit_3_pure : query_partial_solve_wit_3_pure.
Axiom proof_of_query_partial_solve_wit_3 : query_partial_solve_wit_3.
Axiom proof_of_query_partial_solve_wit_4_pure : query_partial_solve_wit_4_pure.
Axiom proof_of_query_partial_solve_wit_4 : query_partial_solve_wit_4.
Axiom proof_of_query_partial_solve_wit_5_pure : query_partial_solve_wit_5_pure.
Axiom proof_of_query_partial_solve_wit_5 : query_partial_solve_wit_5.
Axiom proof_of_query_partial_solve_wit_6_pure : query_partial_solve_wit_6_pure.
Axiom proof_of_query_partial_solve_wit_6 : query_partial_solve_wit_6.
Axiom proof_of_query_partial_solve_wit_7_pure : query_partial_solve_wit_7_pure.
Axiom proof_of_query_partial_solve_wit_7 : query_partial_solve_wit_7.
Axiom proof_of_query_partial_solve_wit_8_pure : query_partial_solve_wit_8_pure.
Axiom proof_of_query_partial_solve_wit_8 : query_partial_solve_wit_8.
Axiom proof_of_query_partial_solve_wit_9_pure : query_partial_solve_wit_9_pure.
Axiom proof_of_query_partial_solve_wit_9 : query_partial_solve_wit_9.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10_pure : solver_partial_solve_wit_10_pure.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13_pure : solver_partial_solve_wit_13_pure.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
