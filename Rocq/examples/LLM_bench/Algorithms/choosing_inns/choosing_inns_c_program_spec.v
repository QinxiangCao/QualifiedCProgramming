From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.choosing_inns Require Export choosing_inns_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_lib.
Module Export ProgramPredicates := choosing_inns_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module countChoosingInns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (colors_l: (@list Z)),
ALL (costs_l: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32], i64)%ctype
  (fun '((_ as colors), ((_ as costs), ((_ as n), ((_ as k), (_ as p))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= 100) ”
  &&  “ (((@Zlength Z) (colors_l)) = n) ”
  &&  “ (((@Zlength Z) (costs_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) colors_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((k - 1 ))) colors_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) costs_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) costs_l ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )))
  (fun '((_ as colors), ((_ as costs), ((_ as n), ((_ as k), (_ as p))))) retval =>
  (“ (InnsPairAnswer colors_l costs_l n p retval ) ”
  &&  (IntArray.full colors n colors_l )
  **  (IntArray.full costs n costs_l )))
  F.
End WithCEnv.
End countChoosingInns.
Module copyCounts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (seen_l: (@list Z)),
ALL (good_old: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as seen), ((_ as good), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) seen_l ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_old)) = k) ”
  &&  “ ((@Forall Z) (Z.le (0)) good_old ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) good_old ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_old )))
  (fun '((_ as seen), ((_ as good), (_ as k))) (_ : unit) =>
  ((IntArray.full seen k seen_l )
  **  (IntArray.full good k seen_l )))
  F.
End WithCEnv.
End copyCounts.
Module initCounts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as seen), ((_ as good), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 50) ”
  &&  (IntArray.undef_full seen k )
  **  (IntArray.undef_full good k )))
  (fun '((_ as seen), ((_ as good), (_ as k))) (_ : unit) =>
  (EX (seen_l: (@list Z))  (good_l: (@list Z)) ,
  “ (((@Zlength Z) (seen_l)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) seen_l ) ”
  &&  “ (((@Zlength Z) (good_l)) = k) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) good_l ) ”
  &&  (IntArray.full seen k seen_l )
  **  (IntArray.full good k good_l )))
  F.
End WithCEnv.
End initCounts.
End Specs.

Module FnPtrSpec.
Module countChoosingInns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "countChoosingInns" ) ) Specs.countChoosingInns.default.
End WithCEnv.
End countChoosingInns.
Module copyCounts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copyCounts" ) ) Specs.copyCounts.default.
End WithCEnv.
End copyCounts.
Module initCounts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "initCounts" ) ) Specs.initCounts.default.
End WithCEnv.
End initCounts.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
