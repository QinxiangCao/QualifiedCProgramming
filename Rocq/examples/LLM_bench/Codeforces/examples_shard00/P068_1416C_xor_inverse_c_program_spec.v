From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P068_1416C_xor_inverse_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.
Module Export ProgramPredicates := P068_1416C_xor_inverse_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64;  * i32], void)%ctype :=
  fun F =>
ALL (input_values: (@list Z)),
ALL (a_before: Z),
ALL (tmp_before: Z),
HoareFun ([ * i32; i32;  * i64;  * i32], void)%ctype
  (fun '((_ as input), ((_ as n), ((_ as out_inv), (_ as out_x)))) =>
  (“ (1 <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_before)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)))
  (fun '((_ as input), ((_ as n), ((_ as out_inv), (_ as out_x)))) (_ : unit) =>
  (EX (inv: Z)  (x: Z)  (cost_post: (@list (@list Z))) ,
  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_post )
  **  ((( &( "a" ) )) # Ptr  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> 0)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  (IntArray.undef_full ptr cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (EX (cells: (@list (@option Z))) ,
  “ (retval <> 0) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = cap) ”
  &&  (IntArray.mixed_full retval cap cells )))
  F.
End WithCEnv.
End malloc.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (n_total: Z),
ALL (a_p: Z),
ALL (tmp_p: Z),
ALL (capacity: Z),
ALL (before: (@list Z)),
ALL (scratch: (@list (@option Z))),
ALL (cost_before: (@list (@list Z))),
HoareFun ([i32; i32; i32], void)%ctype
  (fun '((_ as l), ((_ as r), (_ as bit))) =>
  (“ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ ((-1) <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ (((@Zlength (@list Z)) (cost_before)) = 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (CostBound cost_before capacity ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )))
  (fun '((_ as l), ((_ as r), (_ as bit))) (_ : unit) =>
  (EX (after: (@list Z))  (scratch_after: (@list (@option Z)))  (cost_after: (@list (@list Z))) ,
  “ (SolveEffect before after cost_before cost_after l r bit ) ”
  &&  “ (CostBound cost_after (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total after )
  **  (IntArray.mixed_full tmp_p n_total scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )))
  F.
End WithCEnv.
End solve.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End WithCEnv.
End solve.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
