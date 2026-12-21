From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export minisat_qcp_compat_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Module Export ProgramPredicates := minisat_qcp_compat_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double)], i32)%ctype
  (fun x =>
  (TT && emp ))
  (fun x retval =>
  (TT && emp ))
  F.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32], i32)%ctype :=
  fun F =>
ALL (v: fp64),
ALL (z: Z),
HoareFun ([ * (CT_basic CT_double); i32], i32)%ctype
  (fun '((_ as seed), (_ as size)) =>
  (“ (size >= 1) ”
  &&  “ (fp64_eq v (Z_to_fp64 (z))) ”
  &&  “ (1 <= z) ”
  &&  “ (z <= 2147483646) ”
  &&  ((seed) # Double  |-> v)))
  (fun '((_ as seed), (_ as size)) retval =>
  (EX (v2: fp64)  (z2: Z) ,
  “ (fp64_eq v2 (Z_to_fp64 (z2))) ”
  &&  “ (1 <= z2) ”
  &&  “ (z2 <= 2147483646) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < size) ”
  &&  ((seed) # Double  |-> v2)))
  F.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
ALL (v: fp64),
ALL (z: Z),
HoareFun ([ * (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun seed =>
  (“ (fp64_eq v (Z_to_fp64 (z))) ”
  &&  “ (1 <= z) ”
  &&  “ (z <= 2147483646) ”
  &&  ((seed) # Double  |-> v)))
  (fun seed retval =>
  (EX (v2: fp64)  (z2: Z) ,
  “ (fp64_eq v2 (Z_to_fp64 (z2))) ”
  &&  “ (1 <= z2) ”
  &&  “ (z2 <= 2147483646) ”
  &&  “ (fp64_ge retval (fp64_of_real ((0.0)%R)) ) ”
  &&  “ (fp64_lt retval (fp64_of_real ((1.0)%R)) ) ”
  &&  ((seed) # Double  |-> v2)))
  F.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32; i32; i32;  * i32],  * struct "vecp_t")%ctype :=
  fun F =>
ALL (wm: (@list (@list Z))),
ALL (physical: Z),
ALL (preferred: Z),
HoareFun ([ * struct "vecp_t"; i32; i32; i32;  * i32],  * struct "vecp_t")%ctype
  (fun '((_ as p), ((_ as n), ((_ as old_cap), ((_ as required), (_ as new_cap))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= old_cap) ”
  &&  “ ((2 * old_cap ) <= physical) ”
  &&  “ (physical <= INT_MAX) ”
  &&  “ (vec_buf_ok physical p ) ”
  &&  “ (old_cap < required) ”
  &&  “ (required <= preferred) ”
  &&  “ ((2 * preferred ) <= INT_MAX) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (wlists_rep p n wm )
  **  (VecpArray.undef_seg p (2 * n ) physical )))
  (fun '((_ as p), ((_ as n), ((_ as old_cap), ((_ as required), (_ as new_cap))))) retval =>
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (required <= actual) ”
  &&  “ (actual <= preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (wlists_rep retval n wm )
  **  (VecpArray.undef_seg retval (2 * n ) (2 * actual ) )))
  F.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32; i32; i32;  * i32],  * (CT_basic CT_double))%ctype :=
  fun F =>
ALL (l: (@list fp64)),
ALL (physical: Z),
ALL (preferred: Z),
HoareFun ([ * (CT_basic CT_double); i32; i32; i32;  * i32],  * (CT_basic CT_double))%ctype
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) =>
  (“ (0 <= size) ”
  &&  “ (size <= old_cap) ”
  &&  “ (old_cap <= physical) ”
  &&  “ (physical <= INT_MAX) ”
  &&  “ (vec_buf_ok physical p ) ”
  &&  “ (old_cap < required) ”
  &&  “ (required <= preferred) ”
  &&  “ (preferred <= INT_MAX) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (DoubleArray.seg p 0 size l )
  **  (DoubleArray.undef_seg p size physical )))
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) retval =>
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (required <= actual) ”
  &&  “ (actual <= preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (DoubleArray.seg retval 0 size l )
  **  (DoubleArray.undef_seg retval size actual )))
  F.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32;  * i32],  * i8)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (physical: Z),
ALL (preferred: Z),
HoareFun ([ * i8; i32; i32; i32;  * i32],  * i8)%ctype
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) =>
  (“ (0 <= size) ”
  &&  “ (size <= old_cap) ”
  &&  “ (old_cap <= physical) ”
  &&  “ (physical <= INT_MAX) ”
  &&  “ (vec_buf_ok physical p ) ”
  &&  “ (old_cap < required) ”
  &&  “ (required <= preferred) ”
  &&  “ (preferred <= INT_MAX) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (CharArray.seg p 0 size l )
  **  (CharArray.undef_seg p size physical )))
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) retval =>
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (required <= actual) ”
  &&  “ (actual <= preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (CharArray.seg retval 0 size l )
  **  (CharArray.undef_seg retval size actual )))
  F.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32; i32; i32;  * i32],  *  * void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (physical: Z),
ALL (preferred: Z),
HoareFun ([ *  * void; i32; i32; i32;  * i32],  *  * void)%ctype
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) =>
  (“ (0 <= size) ”
  &&  “ (size <= old_cap) ”
  &&  “ (old_cap <= physical) ”
  &&  “ (physical <= INT_MAX) ”
  &&  “ (vec_buf_ok physical p ) ”
  &&  “ (old_cap < required) ”
  &&  “ (required <= preferred) ”
  &&  “ (preferred <= INT_MAX) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (PtrArray.seg p 0 size l )
  **  (PtrArray.undef_seg p size physical )))
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) retval =>
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (required <= actual) ”
  &&  “ (actual <= preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (PtrArray.seg retval 0 size l )
  **  (PtrArray.undef_seg retval size actual )))
  F.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (physical: Z),
ALL (preferred: Z),
HoareFun ([ * i32; i32; i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) =>
  (“ (0 <= size) ”
  &&  “ (size <= old_cap) ”
  &&  “ (old_cap <= physical) ”
  &&  “ (physical <= INT_MAX) ”
  &&  “ (vec_buf_ok physical p ) ”
  &&  “ (old_cap < required) ”
  &&  “ (required <= preferred) ”
  &&  “ (preferred <= INT_MAX) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (IntArray.seg p 0 size l )
  **  (IntArray.undef_seg p size physical )))
  (fun '((_ as p), ((_ as size), ((_ as old_cap), ((_ as required), (_ as new_cap))))) retval =>
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (required <= actual) ”
  &&  “ (actual <= preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (IntArray.seg retval 0 size l )
  **  (IntArray.undef_seg retval size actual )))
  F.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (is_learnt: bool),
HoareFun ([ * struct "clause_t"], void)%ctype
  (fun c =>
  ((MiniSatClause.owned c is_learnt size )))
  (fun c (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32],  * struct "clause_t")%ctype :=
  fun F =>
HoareFun ([i32; i32],  * struct "clause_t")%ctype
  (fun '((_ as size), (_ as learnt)) =>
  (“ (size > 1) ”
  &&  “ (0 <= learnt) ”
  &&  “ (learnt <= 1) ”
  &&  emp))
  (fun '((_ as size), (_ as learnt)) retval =>
  (“ (retval <> 0) ”
  &&  “ ((retval % ( 2 ) ) = 0) ”
  &&  “ ((Z.land retval 1) = 0) ”
  &&  (MiniSatClause.undef retval (solver_selected_is_learnt (learnt)) size )))
  F.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype :=
  fun F =>
HoareFun ([],  * struct "solver_t")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (solver_storage_undef retval )))
  F.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (TT && emp ))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (msat_fp64_value retval ) ”
  &&  emp))
  F.
End WithCEnv.
End pow.
End Specs.

Module FnPtrSpec.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_budget_to_int" ) ) Specs.minisat_budget_to_int.default.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "irand" ) ) Specs.irand.default.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "drand" ) ) Specs.drand.default.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_vecp_array_grow" ) ) Specs.minisat_vecp_array_grow.default.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_double_array_grow" ) ) Specs.minisat_double_array_grow.default.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_char_array_grow" ) ) Specs.minisat_char_array_grow.default.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_ptr_array_grow" ) ) Specs.minisat_ptr_array_grow.default.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_int_array_grow" ) ) Specs.minisat_int_array_grow.default.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_clause_free" ) ) Specs.minisat_clause_free.default.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_clause_alloc" ) ) Specs.minisat_clause_alloc.default.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_solver_alloc" ) ) Specs.minisat_solver_alloc.default.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pow" ) ) Specs.pow.default.
End WithCEnv.
End pow.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
