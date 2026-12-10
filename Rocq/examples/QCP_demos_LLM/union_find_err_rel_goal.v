From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.
Local Open Scope monad.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.

Module Specs.
Module uf_union_c.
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
End uf_union_c.
Module uf_find_c.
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
End uf_find_c.
End Specs.

Module FnPtrSpec.
Module uf_union_c.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_union_c" ) ) Specs.uf_union_c.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_union_c" ) ) Specs.uf_union_c.high_level_spec.
End uf_union_c.
Module uf_find_c.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "uf_find_c" ) ) Specs.uf_find_c.high_level_spec.
End uf_find_c.
End FnPtrSpec.

(*----- Function uf_find_c -----*)

Definition uf_find_c_entail_wit_1 :=
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((Znth x ps 0) = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps 0))) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
) \/
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps 0))) X ) ”
  &&  emp
).

Definition uf_find_c_entail_wit_1_split_goal_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X )),
  ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps 0))) X )
.

Definition uf_find_c_entail_wit_2 :=
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (p: Z)  (PreH1 : (p <> x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (p = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
) \/
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p <> x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X ) ”
  &&  “ (p < n) ”
  &&  “ (0 <= p) ”
  &&  emp
).

Definition uf_find_c_entail_wit_2_split_goal_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p <> x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X )
.

Definition uf_find_c_entail_wit_2_split_goal_2 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p <> x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  (p < n)
.

Definition uf_find_c_entail_wit_2_split_goal_3 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p <> x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  (0 <= p)
.

Definition uf_find_c_entail_wit_3 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (p: Z) (retval: Z) (ps1: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (retval)) X )) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= p)) (PreH9 : (p < n)) (PreH10 : (p = ((@Znth Z) (x) (ps) (0)))),
  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )
|--
  EX (ps1_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (p = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (retval)) X ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs )
.

Definition uf_find_c_entail_wit_4 :=
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (ps1: (@list Z)) (r: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH8 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (r)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (x) (r) (ps1)) )
  **  (IntArray.full rank n rs )
|--
  EX (ps1_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (p = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (x) (r) (ps1_2))) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (r)) X ) ”
  &&  (IntArray.full parent n ((@replace_Znth Z) (x) (r) (ps1_2)) )
  **  (IntArray.full rank n rs )
) \/
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (ps1: (@list Z)) (r: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH8 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (r)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (x) (r) (ps1))) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (r)) X ) ”
  &&  emp
).

Definition uf_find_c_entail_wit_4_split_goal_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (ps1: (@list Z)) (r: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH8 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (r)) X )),
  ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (x) (r) (ps1))) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (r)) X )
.

Definition uf_find_c_return_wit_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (ps1: (@list Z)) (p: Z) (r: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH4 : (0 <= r)) (PreH5 : (r < n)) (PreH6 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (x) (r) (ps1))) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (r)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (x) (r) (ps1)) )
  **  (IntArray.full rank n rs )
|--
  EX (ps1_2: (@list Z)) ,
  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (r)) X ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs )
.

Definition uf_find_c_return_wit_2 :=
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (p: Z)  (PreH1 : (p = x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  EX (ps1: (@list Z)) ,
  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (x)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )
) \/
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p = x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (x)) X ) ”
  &&  emp
).

Definition uf_find_c_return_wit_2_split_goal_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (x: Z) (p: Z)  (PreH1 : (p = x)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH7 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X )),
  ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (x)) X )
.

Definition uf_find_c_partial_solve_wit_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X ) ”
  &&  (((parent + (x * sizeof(INT)))) # Int  |-> (Znth x ps 0))
  **  (IntArray.missing_i parent x 0 n ps )
  **  (IntArray.full rank n rs )
.

Definition uf_find_c_partial_solve_wit_2 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= p)) (PreH6 : (p < n)) (PreH7 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH8 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (p = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z Z) ((uf_find (p))) ((uf_find_after_rec (x)))) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
.

Definition uf_find_c_partial_solve_wit_3 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (Z -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (ps1: (@list Z)) (r: Z) (p: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Z) (x) (ps) (0)))) (PreH8 : ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (r)) X )),
  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (p = ((@Znth Z) (x) (ps) (0))) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state Z)) ((uf_find_after_rec (x))) (r)) X ) ”
  &&  (((parent + (x * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent x 0 n ps1 )
  **  (IntArray.full rank n rs )
.

(*----- Function uf_union_c -----*)

Definition uf_union_c_safety_wit_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "rank" ) )) # Ptr  |-> rank)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ry" ) )) # Int  |-> ry)
  **  ((( &( "rx_rank" ) )) # Int  |-> rx_rank)
  **  ((( &( "ry_rank" ) )) # Int  |-> ry_rank)
  **  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  “ ((ry_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ry_rank + 1 )) ”
.

Definition uf_union_c_safety_wit_2 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "rank" ) )) # Ptr  |-> rank)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ry" ) )) # Int  |-> ry)
  **  ((( &( "rx_rank" ) )) # Int  |-> rx_rank)
  **  ((( &( "ry_rank" ) )) # Int  |-> ry_rank)
  **  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition uf_union_c_entail_wit_1 :=
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
) \/
(
forall (ps: (@list Z)) (rs: (@list Z)) (X: (unit -> (uf_state -> Prop))) (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_1_split_goal_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (unit -> (uf_state -> Prop))) (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X )
.

Definition uf_union_c_entail_wit_2 :=
forall (rs: (@list Z)) (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (retval: Z) (ps1: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (retval)) X )) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)),
  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )
|--
  EX (ps1_2: (@list Z))  (rs1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (retval)) X ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_entail_wit_3 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (y: Z) (rs1: (@list Z)) (rx: Z) (retval: Z) (ps1: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (retval)) X )) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= rx)) (PreH7 : (rx < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)),
  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
|--
  EX (ps2: (@list Z))  (rs2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (retval)) X ) ”
  &&  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
.

Definition uf_union_c_entail_wit_4 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx = ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (ry = rx) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2_2) (rs2_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps2_2 )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx = ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_4_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx = ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )
.

Definition uf_union_c_entail_wit_5 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx <> ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  (IntArray.full rank n rs2 )
  **  (IntArray.full parent n ps2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ ((Znth rx rs2 0) = ((@Znth Z) (rx) (rs2_2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2_2) (rs2_2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 0))) X ) ”
  &&  (IntArray.full parent n ps2_2 )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx <> ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 0))) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_5_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx <> ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 0))) X )
.

Definition uf_union_c_entail_wit_6 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx <> ry)) (PreH8 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X )),
  (IntArray.full rank n rs2 )
  **  (IntArray.full parent n ps2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ((@Znth Z) (rx) (rs2_2) (0))) ”
  &&  “ ((Znth ry rs2 0) = ((@Znth Z) (ry) (rs2_2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2_2) (rs2_2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 0))) X ) ”
  &&  (IntArray.full parent n ps2_2 )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx <> ry)) (PreH8 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 0))) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_6_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx <> ry)) (PreH8 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 0))) X )
.

Definition uf_union_c_entail_wit_7 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (ry_rank < rx_rank)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx <> ry)) (PreH9 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH10 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH11 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (ry) (rx) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (ry_rank < rx_rank) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (ry) (rx) (ps2_2))) (rs2_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ((@replace_Znth Z) (ry) (rx) (ps2_2)) )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (ry_rank < rx_rank)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx <> ry)) (PreH9 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH10 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH11 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (ry) (rx) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_7_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (ry_rank < rx_rank)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx <> ry)) (PreH9 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH10 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH11 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (ry) (rx) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )
.

Definition uf_union_c_entail_wit_8 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank < ry_rank) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2_2))) (rs2_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2_2)) )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_8_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )
.

Definition uf_union_c_entail_wit_9 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ry_rank) ”
  &&  “ (ry_rank = ((@Znth Z) (ry) (rs2_2) (0))) ”
  &&  “ ((ry_rank + 1 ) <= INT_MAX) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2_2))) (rs2_2)))) (bump_rank (ry)) X ) ”
  &&  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2_2)) )
  **  (IntArray.full rank n rs2_2 )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X ) ”
  &&  “ ((ry_rank + 1 ) <= INT_MAX) ”
  &&  emp
).

Definition uf_union_c_entail_wit_9_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )
.

Definition uf_union_c_entail_wit_9_split_goal_2 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  ((ry_rank + 1 ) <= INT_MAX)
.

Definition uf_union_c_entail_wit_10 :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  (IntArray.full rank n ((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2)) )
  **  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
|--
  EX (ps2_2: (@list Z))  (rs2_2: (@list Z)) ,
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ry_rank) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2_2))) (((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2_2)))))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2_2)) )
  **  (IntArray.full rank n ((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2_2)) )
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  TT && emp 
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2)))))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition uf_union_c_entail_wit_10_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2)))))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )
.

Definition uf_union_c_return_wit_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (ry = rx)) (PreH4 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_return_wit_2 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (ry_rank: Z) (rx_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (ry_rank < rx_rank)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (ry) (rx) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (ry) (rx) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_return_wit_3 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank < ry_rank)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_return_wit_4 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2)))))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n ((@replace_Znth Z) (ry) ((ry_rank + 1 )) (rs2)) )
|--
  EX (ps1: (@list Z))  (rs1: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_partial_solve_wit_1 :=
forall (ps: (@list Z)) (rs: (@list Z)) (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X )),
  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs )
.

Definition uf_union_c_partial_solve_wit_2_pure :=
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (ps1: (@list Z)) (rs1: (@list Z)) (rx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (rx)) X )),
  ((( &( "ry" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "rank" ) )) # Ptr  |-> rank)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X ) ”
) \/
(
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (ps1: (@list Z)) (rs1: (@list Z)) (rx: Z)  (PreH1 : (rx <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (rx >= INT_MIN)) (PreH5 : (y >= INT_MIN)) (PreH6 : (x >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (0 <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (0 <= rx)) (PreH11 : (rx < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (rx)) X )),
  ((( &( "ry" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "rank" ) )) # Ptr  |-> rank)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X ) ”
).

Definition uf_union_c_partial_solve_wit_2_pure_split_goal_1 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) (ps1: (@list Z)) (rs1: (@list Z)) (rx: Z)  (PreH1 : (rx <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (rx >= INT_MIN)) (PreH5 : (y >= INT_MIN)) (PreH6 : (x >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (0 <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (0 <= rx)) (PreH11 : (rx < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (rx)) X )),
  ((( &( "ry" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "rank" ) )) # Ptr  |-> rank)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
|--
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X ) ”
.

Definition uf_union_c_partial_solve_wit_2_aux :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (y: Z) (ps1: (@list Z)) (rs1: (@list Z)) (rx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (rx)) X )),
  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_x (y))) (rx)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )
.

Definition uf_union_c_partial_solve_wit_2 := uf_union_c_partial_solve_wit_2_pure -> uf_union_c_partial_solve_wit_2_aux.

Definition uf_union_c_partial_solve_wit_3 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z)  (PreH1 : (rx <> ry)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  “ (rx <> ry) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Z (@ MonadErr.M  uf_state unit)) ((uf_union_after_find_y (rx))) (ry)) X ) ”
  &&  (((rank + (rx * sizeof(INT)))) # Int  |-> (Znth rx rs2 0))
  **  (IntArray.missing_i rank rx 0 n rs2 )
  **  (IntArray.full parent n ps2 )
.

Definition uf_union_c_partial_solve_wit_4 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= rx)) (PreH4 : (rx < n)) (PreH5 : (0 <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx <> ry)) (PreH8 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ((@Znth Z) (rx) (rs2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X ) ”
  &&  (((rank + (ry * sizeof(INT)))) # Int  |-> (Znth ry rs2 0))
  **  (IntArray.missing_i rank ry 0 n rs2 )
  **  (IntArray.full parent n ps2 )
.

Definition uf_union_c_partial_solve_wit_5 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (ry_rank < rx_rank)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= rx)) (PreH5 : (rx < n)) (PreH6 : (0 <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx <> ry)) (PreH9 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH10 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH11 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  “ (ry_rank < rx_rank) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ((@Znth Z) (rx) (rs2) (0))) ”
  &&  “ (ry_rank = ((@Znth Z) (ry) (rs2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X ) ”
  &&  (((parent + (ry * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent ry 0 n ps2 )
  **  (IntArray.full rank n rs2 )
.

Definition uf_union_c_partial_solve_wit_6 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  “ (rx_rank < ry_rank) ”
  &&  “ (ry_rank >= rx_rank) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ((@Znth Z) (rx) (rs2) (0))) ”
  &&  “ (ry_rank = ((@Znth Z) (ry) (rs2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X ) ”
  &&  (((parent + (rx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent rx 0 n ps2 )
  **  (IntArray.full rank n rs2 )
.

Definition uf_union_c_partial_solve_wit_7 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= rx)) (PreH6 : (rx < n)) (PreH7 : (0 <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx <> ry)) (PreH10 : (rx_rank = ((@Znth Z) (rx) (rs2) (0)))) (PreH11 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH12 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X )),
  (IntArray.full parent n ps2 )
  **  (IntArray.full rank n rs2 )
|--
  “ (rx_rank >= ry_rank) ”
  &&  “ (ry_rank >= rx_rank) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ((@Znth Z) (rx) (rs2) (0))) ”
  &&  “ (ry_rank = ((@Znth Z) (ry) (rs2) (0))) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X ) ”
  &&  (((parent + (rx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent rx 0 n ps2 )
  **  (IntArray.full rank n rs2 )
.

Definition uf_union_c_partial_solve_wit_8 :=
forall (X: (unit -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (ps2: (@list Z)) (rs2: (@list Z)) (rx: Z) (ry: Z) (rx_rank: Z) (ry_rank: Z)  (PreH1 : (0 <= rx)) (PreH2 : (rx < n)) (PreH3 : (0 <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx <> ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Z) (ry) (rs2) (0)))) (PreH8 : ((ry_rank + 1 ) <= INT_MAX)) (PreH9 : ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X )),
  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
  **  (IntArray.full rank n rs2 )
|--
  “ (0 <= rx) ”
  &&  “ (rx < n) ”
  &&  “ (0 <= ry) ”
  &&  “ (ry < n) ”
  &&  “ (rx <> ry) ”
  &&  “ (rx_rank = ry_rank) ”
  &&  “ (ry_rank = ((@Znth Z) (ry) (rs2) (0))) ”
  &&  “ ((ry_rank + 1 ) <= INT_MAX) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (((@replace_Znth Z) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X ) ”
  &&  (((rank + (ry * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rank ry 0 n rs2 )
  **  (IntArray.full parent n ((@replace_Znth Z) (rx) (ry) (ps2)) )
.

(* Shallow FunAssertion specs for uf_union_c. *)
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

Definition uf_union_c_low_level_spec_entail_high_level_spec :=
forall (ps: (@list Z)) (rs: (@list Z)) (repr_of: (Z -> Z)) (n: Z) (parent: Z) (rank: Z) (x: Z) (y: Z) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs ))
|--
EX (ps_2: (@list Z)) (rs_2: (@list Z)) (X: (unit -> (uf_state -> Prop))) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_union (x) (y)) X ) ”
  &&  (IntArray.full parent n ps_2 )
  **  (IntArray.full rank n rs_2 ))
  **
  (  (EX (ps1_2: (@list Z))  (rs1_2: (@list Z)) ,
  “ ((@safeExec uf_state unit) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs1_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ unit) (tt)) X ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs1_2 ))
  -*
  (EX (ps1: (@list Z))  (rs1: (@list Z))  (repr_of1: (Z -> Z)) ,
  “ (uf_abstract (uf_state_of (n) (ps1) (rs1)) repr_of1 ) ”
  &&  “ (merge (valid ((uf_state_of (n) (ps1) (rs1)))) repr_of x y repr_of1 ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs1 )))
.

(* Shallow FunAssertion specs for uf_find_c. *)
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

Definition uf_find_c_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (ps: (@list Z)) (rs: (@list Z)) (c: (Z -> (@ MonadErr.M  uf_state B))) (X: (B -> (uf_state -> Prop))) (n: Z) (parent: Z) (rank: Z) (x: Z) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps) (rs)))) ((@Monad.bind ( MonadErr.M  uf_state) _ Z B) ((uf_find (x))) (c)) X ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs ))
|--
EX (ps_2: (@list Z)) (rs_2: (@list Z)) (X_2: (Z -> (uf_state -> Prop))) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_find (x)) X_2 ) ”
  &&  (IntArray.full parent n ps_2 )
  **  (IntArray.full rank n rs_2 ))
  **
  (ALL (retval: Z),
  (EX (ps1_2: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (retval)) X_2 ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs_2 ))
  -*
  (EX (ps1: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state B) ((@equiv uf_state _) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Z (@ MonadErr.M  uf_state B)) (c) (retval)) X ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
.

Definition uf_find_c_low_level_spec_entail_high_level_spec :=
forall (ps: (@list Z)) (rs: (@list Z)) (repr_of: (Z -> Z)) (n: Z) (parent: Z) (rank: Z) (x: Z) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps )
  **  (IntArray.full rank n rs ))
|--
EX (ps_2: (@list Z)) (rs_2: (@list Z)) (X: (Z -> (uf_state -> Prop))) ,
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_find (x)) X ) ”
  &&  (IntArray.full parent n ps_2 )
  **  (IntArray.full rank n rs_2 ))
  **
  (ALL (retval: Z),
  (EX (ps1_2: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ ((@safeExec uf_state Z) ((@equiv uf_state _) ((uf_state_of (n) (ps1_2) (rs_2)))) ((@Monad.ret ( MonadErr.M  uf_state) _ Z) (retval)) X ) ”
  &&  (IntArray.full parent n ps1_2 )
  **  (IntArray.full rank n rs_2 ))
  -*
  (EX (ps1: (@list Z)) ,
  “ (retval = (repr_of (x))) ”
  &&  “ (uf_abstract (uf_state_of (n) (ps1) (rs)) repr_of ) ”
  &&  (IntArray.full parent n ps1 )
  **  (IntArray.full rank n rs )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.

Axiom proof_of_uf_find_c_entail_wit_1 : uf_find_c_entail_wit_1.
Axiom proof_of_uf_find_c_entail_wit_2 : uf_find_c_entail_wit_2.
Axiom proof_of_uf_find_c_entail_wit_3 : uf_find_c_entail_wit_3.
Axiom proof_of_uf_find_c_entail_wit_4 : uf_find_c_entail_wit_4.
Axiom proof_of_uf_find_c_return_wit_1 : uf_find_c_return_wit_1.
Axiom proof_of_uf_find_c_return_wit_2 : uf_find_c_return_wit_2.
Axiom proof_of_uf_find_c_partial_solve_wit_1 : uf_find_c_partial_solve_wit_1.
Axiom proof_of_uf_find_c_partial_solve_wit_2 : uf_find_c_partial_solve_wit_2.
Axiom proof_of_uf_find_c_partial_solve_wit_3 : uf_find_c_partial_solve_wit_3.
Axiom proof_of_uf_union_c_safety_wit_1 : uf_union_c_safety_wit_1.
Axiom proof_of_uf_union_c_safety_wit_2 : uf_union_c_safety_wit_2.
Axiom proof_of_uf_union_c_entail_wit_1 : uf_union_c_entail_wit_1.
Axiom proof_of_uf_union_c_entail_wit_2 : uf_union_c_entail_wit_2.
Axiom proof_of_uf_union_c_entail_wit_3 : uf_union_c_entail_wit_3.
Axiom proof_of_uf_union_c_entail_wit_4 : uf_union_c_entail_wit_4.
Axiom proof_of_uf_union_c_entail_wit_5 : uf_union_c_entail_wit_5.
Axiom proof_of_uf_union_c_entail_wit_6 : uf_union_c_entail_wit_6.
Axiom proof_of_uf_union_c_entail_wit_7 : uf_union_c_entail_wit_7.
Axiom proof_of_uf_union_c_entail_wit_8 : uf_union_c_entail_wit_8.
Axiom proof_of_uf_union_c_entail_wit_9 : uf_union_c_entail_wit_9.
Axiom proof_of_uf_union_c_entail_wit_10 : uf_union_c_entail_wit_10.
Axiom proof_of_uf_union_c_return_wit_1 : uf_union_c_return_wit_1.
Axiom proof_of_uf_union_c_return_wit_2 : uf_union_c_return_wit_2.
Axiom proof_of_uf_union_c_return_wit_3 : uf_union_c_return_wit_3.
Axiom proof_of_uf_union_c_return_wit_4 : uf_union_c_return_wit_4.
Axiom proof_of_uf_union_c_partial_solve_wit_1 : uf_union_c_partial_solve_wit_1.
Axiom proof_of_uf_union_c_partial_solve_wit_2_pure : uf_union_c_partial_solve_wit_2_pure.
Axiom proof_of_uf_union_c_partial_solve_wit_2 : uf_union_c_partial_solve_wit_2.
Axiom proof_of_uf_union_c_partial_solve_wit_3 : uf_union_c_partial_solve_wit_3.
Axiom proof_of_uf_union_c_partial_solve_wit_4 : uf_union_c_partial_solve_wit_4.
Axiom proof_of_uf_union_c_partial_solve_wit_5 : uf_union_c_partial_solve_wit_5.
Axiom proof_of_uf_union_c_partial_solve_wit_6 : uf_union_c_partial_solve_wit_6.
Axiom proof_of_uf_union_c_partial_solve_wit_7 : uf_union_c_partial_solve_wit_7.
Axiom proof_of_uf_union_c_partial_solve_wit_8 : uf_union_c_partial_solve_wit_8.
Axiom proof_of_uf_union_c_low_level_spec_entail_high_level_spec : uf_union_c_low_level_spec_entail_high_level_spec.
Axiom proof_of_uf_find_c_low_level_spec_entail_low_level_spec_aux : uf_find_c_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_uf_find_c_low_level_spec_entail_high_level_spec : uf_find_c_low_level_spec_entail_high_level_spec.

End VC_Correct.
