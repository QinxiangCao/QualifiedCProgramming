From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P086_639D_bear_and_contribution_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Module Export ProgramPredicates := P086_639D_bear_and_contribution_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i32; i64; i64;  * i64;  * i64;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (contributions: (@list Z)),
HoareFun ([ * i64; i32; i32; i64; i64;  * i64;  * i64;  * i64;  * i64], i64)%ctype
  (fun '((_ as values), ((_ as n), ((_ as k), ((_ as b), ((_ as c), ((_ as shifted), ((_ as cand_t), ((_ as cand_base), (_ as heap))))))))) =>
  (“ (2 <= k) ”
  &&  “ (k <= ((@Zlength Z) (contributions))) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 1000) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((-1000000000) <= (Znth i contributions 0)) /\ ((Znth i contributions 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (contributions))) ”
  &&  (Int64Array.full values n contributions )
  **  (Int64Array.full_shape shifted n )
  **  (Int64Array.full_shape cand_t n )
  **  (Int64Array.full_shape cand_base n )
  **  (Int64Array.full_shape heap n )))
  (fun '((_ as values), ((_ as n), ((_ as k), ((_ as b), ((_ as c), ((_ as shifted), ((_ as cand_t), ((_ as cand_base), (_ as heap))))))))) retval =>
  (“ (Spec k b c contributions retval ) ”
  &&  (Int64Array.full values n contributions )
  **  (Int64Array.full_shape shifted n )
  **  (Int64Array.full_shape cand_t n )
  **  (Int64Array.full_shape cand_base n )
  **  (Int64Array.full_shape heap n )))
  F.
End WithCEnv.
End solver.
Module sort_candidates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], void)%ctype :=
  fun F =>
ALL (t0: (@list Z)),
ALL (b0: (@list Z)),
ALL (tlo: Z),
ALL (thi: Z),
ALL (blo: Z),
ALL (bhi: Z),
HoareFun ([ * i64;  * i64; i32], void)%ctype
  (fun '((_ as cand_t), ((_ as cand_base), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (b0)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((tlo <= (Znth i t0 0)) /\ ((Znth i t0 0) <= thi)) /\ (blo <= (Znth i b0 0))) /\ ((Znth i b0 0) <= bhi))) ”
  &&  (Int64Array.full cand_t n t0 )
  **  (Int64Array.full cand_base n b0 )))
  (fun '((_ as cand_t), ((_ as cand_base), (_ as n))) (_ : unit) =>
  (EX (t1: (@list Z))  (b1: (@list Z)) ,
  “ (((@Zlength Z) (t1)) = n) ”
  &&  “ (((@Zlength Z) (b1)) = n) ”
  &&  “ (ZipPerm t0 b0 t1 b1 ) ”
  &&  “ (Nondecreasing t1 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((tlo <= (Znth i t1 0)) /\ ((Znth i t1 0) <= thi)) /\ (blo <= (Znth i b1 0))) /\ ((Znth i b1 0) <= bhi))) ”
  &&  (Int64Array.full cand_t n t1 )
  **  (Int64Array.full cand_base n b1 )))
  F.
End WithCEnv.
End sort_candidates.
Module sift_candidates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32; i32], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (t0: (@list Z)),
ALL (b0: (@list Z)),
ALL (tlo: Z),
ALL (thi: Z),
ALL (blo: Z),
ALL (bhi: Z),
HoareFun ([ * i64;  * i64; i32; i32], void)%ctype
  (fun '((_ as cand_t), ((_ as cand_base), ((_ as root), (_ as hi)))) =>
  (“ (0 <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < cap) ”
  &&  “ (cap <= 200000) ”
  &&  “ (((@Zlength Z) (t0)) = cap) ”
  &&  “ (((@Zlength Z) (b0)) = cap) ”
  &&  “ (HeapOrderedFrom t0 (hi + 1 ) (root + 1 ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cap)) -> ((((tlo <= (Znth i t0 0)) /\ ((Znth i t0 0) <= thi)) /\ (blo <= (Znth i b0 0))) /\ ((Znth i b0 0) <= bhi))) ”
  &&  (Int64Array.full cand_t cap t0 )
  **  (Int64Array.full cand_base cap b0 )))
  (fun '((_ as cand_t), ((_ as cand_base), ((_ as root), (_ as hi)))) (_ : unit) =>
  (EX (t1: (@list Z))  (b1: (@list Z)) ,
  “ (((@Zlength Z) (t1)) = cap) ”
  &&  “ (((@Zlength Z) (b1)) = cap) ”
  &&  “ (HeapOrderedFrom t1 (hi + 1 ) root ) ”
  &&  “ (ZipPerm t0 b0 t1 b1 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (cap) (t1)) = ((@sublist Z) ((hi + 1 )) (cap) (t0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (cap) (b1)) = ((@sublist Z) ((hi + 1 )) (cap) (b0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cap)) -> ((((tlo <= (Znth i t1 0)) /\ ((Znth i t1 0) <= thi)) /\ (blo <= (Znth i b1 0))) /\ ((Znth i b1 0) <= bhi))) ”
  &&  (Int64Array.full cand_t cap t1 )
  **  (Int64Array.full cand_base cap b1 )))
  F.
End WithCEnv.
End sift_candidates.
Module hpop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (l: (@list Z)),
ALL (hs: Z),
ALL (sm: Z),
HoareFun ([ * i64;  * i32;  * i64], void)%ctype
  (fun '((_ as heap), ((_ as hsize), (_ as hsum))) =>
  (“ (1 <= hs) ”
  &&  “ (hs <= cap) ”
  &&  “ (cap <= 200000) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (HeapOrdered l hs ) ”
  &&  “ (sm = (ZSum (((@sublist Z) (0) (hs) (l))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < hs)) -> (((-1000000000000) <= (Znth i l 0)) /\ ((Znth i l 0) <= 1000000000000))) ”
  &&  “ ((-300000000000000000) <= sm) ”
  &&  “ (sm <= 300000000000000000) ”
  &&  (Int64Array.full heap cap l )
  **  ((hsize) # Int  |-> hs)
  **  ((hsum) # Int64  |-> sm)))
  (fun '((_ as heap), ((_ as hsize), (_ as hsum))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l1)) = cap) ”
  &&  “ (HeapOrdered l1 (hs - 1 ) ) ”
  &&  “ (Permutation ((@sublist Z) (0) (hs) (l)) ((@cons Z) ((Znth 0 l 0)) (((@sublist Z) (0) ((hs - 1 )) (l1)))) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < hs)) -> ((Znth i l 0) <= (Znth 0 l 0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (hs - 1 ))) -> (((-1000000000000) <= (Znth i l1 0)) /\ ((Znth i l1 0) <= 1000000000000))) ”
  &&  (Int64Array.full heap cap l1 )
  **  ((hsize) # Int  |-> (hs - 1 ))
  **  ((hsum) # Int64  |-> (sm - (Znth 0 l 0) ))))
  F.
End WithCEnv.
End hpop.
Module hpush.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32;  * i64; i64], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (l: (@list Z)),
ALL (hs: Z),
ALL (sm: Z),
HoareFun ([ * i64;  * i32;  * i64; i64], void)%ctype
  (fun '((_ as heap), ((_ as hsize), ((_ as hsum), (_ as v)))) =>
  (“ (0 <= hs) ”
  &&  “ (hs < cap) ”
  &&  “ (cap <= 200000) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (HeapOrdered l hs ) ”
  &&  “ (sm = (ZSum (((@sublist Z) (0) (hs) (l))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < hs)) -> (((-1000000000000) <= (Znth i l 0)) /\ ((Znth i l 0) <= 1000000000000))) ”
  &&  “ ((-1000000000000) <= v) ”
  &&  “ (v <= 1000000000000) ”
  &&  “ ((-300000000000000000) <= sm) ”
  &&  “ (sm <= 300000000000000000) ”
  &&  (Int64Array.full heap cap l )
  **  ((hsize) # Int  |-> hs)
  **  ((hsum) # Int64  |-> sm)))
  (fun '((_ as heap), ((_ as hsize), ((_ as hsum), (_ as v)))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l1)) = cap) ”
  &&  “ (HeapOrdered l1 (hs + 1 ) ) ”
  &&  “ (Permutation ((@sublist Z) (0) ((hs + 1 )) (l1)) ((@cons Z) (v) (((@sublist Z) (0) (hs) (l)))) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (hs + 1 ))) -> (((-1000000000000) <= (Znth i l1 0)) /\ ((Znth i l1 0) <= 1000000000000))) ”
  &&  (Int64Array.full heap cap l1 )
  **  ((hsize) # Int  |-> (hs + 1 ))
  **  ((hsum) # Int64  |-> (sm + v ))))
  F.
End WithCEnv.
End hpush.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module sort_candidates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_candidates" ) ) Specs.sort_candidates.default.
End WithCEnv.
End sort_candidates.
Module sift_candidates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_candidates" ) ) Specs.sift_candidates.default.
End WithCEnv.
End sift_candidates.
Module hpop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hpop" ) ) Specs.hpop.default.
End WithCEnv.
End hpop.
Module hpush.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hpush" ) ) Specs.hpush.default.
End WithCEnv.
End hpush.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
