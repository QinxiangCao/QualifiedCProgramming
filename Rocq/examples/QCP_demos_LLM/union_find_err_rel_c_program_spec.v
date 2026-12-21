From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export union_find_err_rel_c_program.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.
Local Open Scope monad.
Module Export ProgramPredicates := union_find_err_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module uf_union_c.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (X: (unit -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) (_ : unit) =>
  (EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (repr_of: (Z -> Z)),
HoareFun ([i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) (_ : unit) =>
  (EX (ps1: (@list Z))  (rs1: (@list Z))  (repr_of1: (Z -> Z)) ,
  “ (uf_abstract (uf_state_of (n) (ps1) (rs1)) repr_of1 ) ”
  &&  “ (merge (valid ((uf_state_of (n) (ps1) (rs1)))) repr_of x y repr_of1 ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )))
  F.
End WithCEnv.
End uf_union_c.
Module uf_find_c.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (X: (Z -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (retval)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL B : Type,
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (c: (Z -> (@ MonadErr.M  uf_state B))),
ALL (X: (B -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z B) ((uf_find (x))) (c)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state B)) (c) (retval)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (repr_of: (Z -> Z)),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (retval = (repr_of (x))) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps1) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.
End WithCEnv.
End uf_find_c.
End Specs.

Module FnPtrSpec.
Module uf_union_c.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_union_c" ) ) Specs.uf_union_c.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_union_c" ) ) Specs.uf_union_c.high_level_spec.
End WithCEnv.
End uf_union_c.
Module uf_find_c.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.high_level_spec.
End WithCEnv.
End uf_find_c.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition uf_union_c_sig : FuncSig := ([i32;  * i32;  * i32; i32; i32], void)%ctype.

Definition uf_union_c_low_level_spec : naive_C_Rules.Spec uf_union_c_sig :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (X: (unit -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) (_ : unit) =>
  (EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )))
  F.

Definition uf_union_c_high_level_spec : naive_C_Rules.Spec uf_union_c_sig :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (repr_of: (Z -> Z)),
HoareFun ([i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), ((_ as x), (_ as y))))) (_ : unit) =>
  (EX (ps1: (@list Z))  (rs1: (@list Z))  (repr_of1: (Z -> Z)) ,
  “ (uf_abstract (uf_state_of (n) (ps1) (rs1)) repr_of1 ) ”
  &&  “ (merge (valid ((uf_state_of (n) (ps1) (rs1)))) repr_of x y repr_of1 ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )))
  F.

Definition uf_find_c_sig : FuncSig := ([i32;  * i32;  * i32; i32], i32)%ctype.

Definition uf_find_c_low_level_spec : naive_C_Rules.Spec uf_find_c_sig :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (X: (Z -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (retval)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.

Definition uf_find_c_low_level_spec_aux : naive_C_Rules.Spec uf_find_c_sig :=
  fun F =>
ALL B : Type,
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (c: (Z -> (@ MonadErr.M  uf_state B))),
ALL (X: (B -> (uf_state -> Prop))),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z B) ((uf_find (x))) (c)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state B)) (c) (retval)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.

Definition uf_find_c_high_level_spec : naive_C_Rules.Spec uf_find_c_sig :=
  fun F =>
ALL (ps: (@list Z)),
ALL (rs: (@list Z)),
ALL (repr_of: (Z -> Z)),
HoareFun ([i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )))
  (fun '((_ as n), ((_ as parent), ((_ as rank), (_ as x)))) retval =>
  (EX (ps1: (@list Z)) ,
  “ (retval = (repr_of (x))) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps1) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
  F.

End NamedFunctionSpecs.
