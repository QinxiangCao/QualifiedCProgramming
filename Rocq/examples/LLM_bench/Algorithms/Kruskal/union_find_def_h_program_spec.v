From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Kruskal Require Export union_find_def_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib.
Module Export ProgramPredicates := union_find_def_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module uf_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"], void)%ctype
  (fun uf =>
  ((UF uf n repr_of )))
  (fun uf (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End uf_free.
Module uf_connected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32; i32], i32)%ctype
  (fun '((_ as uf), ((_ as x), (_ as y))) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), ((_ as x), (_ as y))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (uf_different_class repr_of x y ) ”
  &&  (UF uf n repr_of ))
  (“ (retval <> 0) ”
  &&  “ (uf_same_class repr_of x y ) ”
  &&  (UF uf n repr_of ))))
  F.
End WithCEnv.
End uf_connected.
Module uf_union.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32; i32], void)%ctype
  (fun '((_ as uf), ((_ as x), (_ as y))) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), ((_ as x), (_ as y))) (_ : unit) =>
  (EX (repr_of1: (Z -> Z)) ,
  “ (uf_merge n repr_of x y repr_of1 ) ”
  &&  (UF uf n repr_of1 )))
  F.
End WithCEnv.
End uf_union.
Module uf_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32], i32)%ctype
  (fun '((_ as uf), (_ as x)) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), (_ as x)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (retval = (repr_of (x))) ”
  &&  (UF uf n repr_of )))
  F.
End WithCEnv.
End uf_find.
Module uf_create.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "union_find")%ctype :=
  fun F =>
HoareFun ([i32],  * struct "union_find")%ctype
  (fun n =>
  (“ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  emp))
  (fun n retval =>
  (EX (repr_of: (Z -> Z)) ,
  “ (retval <> 0) ”
  &&  “ (uf_initial n repr_of ) ”
  &&  (UF retval n repr_of )))
  F.
End WithCEnv.
End uf_create.
End Specs.

Module FnPtrSpec.
Module uf_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_free" ) ) Specs.uf_free.default.
End WithCEnv.
End uf_free.
Module uf_connected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_connected" ) ) Specs.uf_connected.default.
End WithCEnv.
End uf_connected.
Module uf_union.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_union" ) ) Specs.uf_union.default.
End WithCEnv.
End uf_union.
Module uf_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_find" ) ) Specs.uf_find.default.
End WithCEnv.
End uf_find.
Module uf_create.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_create" ) ) Specs.uf_create.default.
End WithCEnv.
End uf_create.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
