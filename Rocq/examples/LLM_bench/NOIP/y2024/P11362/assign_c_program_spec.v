From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Export assign_c_program.
Import naive_C_Rules.
Require Export SimpleC.EE.LLM_bench.NOIP.y2024.P11362.assign_lib.
Module Export ProgramPredicates := assign_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_assignments.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (old_p: (@list Z)),
ALL (old_d: (@list Z)),
ALL (old_wp: (@list Z)),
ALL (old_wd: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as v), ((_ as positions), ((_ as values), ((_ as work_positions), (_ as work_values))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )))
  (fun '((_ as n), ((_ as m), ((_ as v), ((_ as positions), ((_ as values), ((_ as work_positions), (_ as work_values))))))) retval =>
  (EX (p: (@list Z))  (d: (@list Z))  (wp: (@list Z))  (wd: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (retval = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) )) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )))
  F.
End WithCEnv.
End count_assignments.
Module sort_constraints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (old_p: (@list Z)),
ALL (old_d: (@list Z)),
ALL (old_wp: (@list Z)),
ALL (old_wd: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as m), ((_ as positions), ((_ as values), ((_ as work_positions), (_ as work_values))))) =>
  (“ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )))
  (fun '((_ as m), ((_ as positions), ((_ as values), ((_ as work_positions), (_ as work_values))))) (_ : unit) =>
  (EX (p: (@list Z))  (d: (@list Z))  (wp: (@list Z))  (wd: (@list Z)) ,
  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )))
  F.
End WithCEnv.
End sort_constraints.
Module merge_constraints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (p: (@list Z)),
ALL (d: (@list Z)),
ALL (old_wp: (@list Z)),
ALL (old_wd: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as positions), ((_ as values), ((_ as work_positions), ((_ as work_values), ((_ as lo), ((_ as middle), (_ as hi))))))) =>
  (“ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size old_wp )
  **  (IntArray.full work_values size old_wd )))
  (fun '((_ as positions), ((_ as values), ((_ as work_positions), ((_ as work_values), ((_ as lo), ((_ as middle), (_ as hi))))))) (_ : unit) =>
  (EX (wp: (@list Z))  (wd: (@list Z)) ,
  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (lo) (hi) (p))) (((@sublist Z) (lo) (hi) (d)))) ((@combine Z Z) (((@sublist Z) (lo) (hi) (wp))) (((@sublist Z) (lo) (hi) (wd)))) ) ”
  &&  “ (increasing ((@sublist Z) (lo) (hi) (wp)) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (hi) (size) (wp)) = ((@sublist Z) (hi) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (hi) (size) (wd)) = ((@sublist Z) (hi) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )))
  F.
End WithCEnv.
End merge_constraints.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (“ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 1000000000) ”
  &&  emp))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower base exponent 1000000007 retval ) ”
  &&  emp))
  F.
End WithCEnv.
End mod_power.
End Specs.

Module FnPtrSpec.
Module count_assignments.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_assignments" ) ) Specs.count_assignments.default.
End WithCEnv.
End count_assignments.
Module sort_constraints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_constraints" ) ) Specs.sort_constraints.default.
End WithCEnv.
End sort_constraints.
Module merge_constraints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge_constraints" ) ) Specs.merge_constraints.default.
End WithCEnv.
End merge_constraints.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mod_power" ) ) Specs.mod_power.default.
End WithCEnv.
End mod_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
