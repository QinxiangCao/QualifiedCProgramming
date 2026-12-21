From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Export prison_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1525.prison_lib.
Module Export ProgramPredicates := prison_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module prison_conflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (ll: (@list Z)),
ALL (rr: (@list Z)),
ALL (ww: (@list Z)),
ALL (oldp: (@list Z)),
ALL (olds: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as left), ((_ as right), ((_ as weight), ((_ as n), ((_ as m), ((_ as parent), (_ as size))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0))))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )))
  (fun '((_ as left), ((_ as right), ((_ as weight), ((_ as n), ((_ as m), ((_ as parent), (_ as size))))))) retval =>
  (EX (pl: (@list Z))  (sl: (@list Z)) ,
  “ (PrisonOptimum ll rr ww n retval ) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )))
  F.
End WithCEnv.
End prison_conflicts.
Module prison_feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (ll: (@list Z)),
ALL (rr: (@list Z)),
ALL (ww: (@list Z)),
ALL (oldp: (@list Z)),
ALL (olds: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as left), ((_ as right), ((_ as weight), ((_ as n), ((_ as m), ((_ as threshold), ((_ as parent), (_ as size)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )))
  (fun '((_ as left), ((_ as right), ((_ as weight), ((_ as n), ((_ as m), ((_ as threshold), ((_ as parent), (_ as size)))))))) retval =>
  (EX (pl: (@list Z))  (sl: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (PrisonFeasible ll rr ww n threshold )) ”
  &&  “ ((retval = 0) -> ~((PrisonFeasible ll rr ww n threshold ))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )))
  F.
End WithCEnv.
End prison_feasible.
Module dsu_unite.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (pl: (@list Z)),
ALL (sl: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as parent), ((_ as size), ((_ as length), ((_ as u), (_ as v))))) =>
  (EX (rl: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )))
  (fun '((_ as parent), ((_ as size), ((_ as length), ((_ as u), (_ as v))))) (_ : unit) =>
  (EX (pl1: (@list Z))  (sl1: (@list Z))  (rl1: (@list Z)) ,
  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )))
  F.
End WithCEnv.
End dsu_unite.
Module dsu_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (pl: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as parent), ((_ as length), (_ as vertex))) =>
  (EX (rl: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < length) ”
  &&  “ (PrisonForest pl rl ) ”
  &&  (IntArray.full parent length pl )))
  (fun '((_ as parent), ((_ as length), (_ as vertex))) retval =>
  (“ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (vertex) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  (IntArray.full parent length pl )))
  F.
End WithCEnv.
End dsu_find.
Module dsu_initialize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (oldp: (@list Z)),
ALL (olds: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as parent), ((_ as size), (_ as length))) =>
  (“ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  (IntArray.full parent length oldp )
  **  (IntArray.full size length olds )))
  (fun '((_ as parent), ((_ as size), (_ as length))) (_ : unit) =>
  (EX (pl: (@list Z))  (sl: (@list Z))  (rl: (@list Z)) ,
  “ (PrisonSized pl sl rl ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < length)) -> (((@Znth Z) (x) (rl) (0)) = x)) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )))
  F.
End WithCEnv.
End dsu_initialize.
End Specs.

Module FnPtrSpec.
Module prison_conflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "prison_conflicts" ) ) Specs.prison_conflicts.default.
End WithCEnv.
End prison_conflicts.
Module prison_feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "prison_feasible" ) ) Specs.prison_feasible.default.
End WithCEnv.
End prison_feasible.
Module dsu_unite.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dsu_unite" ) ) Specs.dsu_unite.default.
End WithCEnv.
End dsu_unite.
Module dsu_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dsu_find" ) ) Specs.dsu_find.default.
End WithCEnv.
End dsu_find.
Module dsu_initialize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dsu_initialize" ) ) Specs.dsu_initialize.default.
End WithCEnv.
End dsu_initialize.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
