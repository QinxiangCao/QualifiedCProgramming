From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Export p2668_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2668.p2668_lib.
Module Export ProgramPredicates := p2668_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module cards_needed.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as rank), ((_ as first), ((_ as last), ((_ as count), ((_ as extra_first), ((_ as extra_second), (_ as width))))))) =>
  (“ (0 <= count) ”
  &&  “ (count <= 4) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  emp))
  (fun '((_ as rank), ((_ as first), ((_ as last), ((_ as count), ((_ as extra_first), ((_ as extra_second), (_ as width))))))) retval =>
  (“ (retval = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  emp))
  F.
End WithCEnv.
End cards_needed.
Module cards_try.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition try_body : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) =>
  (“ (hand h ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h )))
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h )))
  F.
Definition try_call : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) =>
  (“ (hand h ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h )))
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h )))
  F.
End WithCEnv.
End cards_try.
Module cards_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition solve_body : naive_C_Rules.Spec ([ * i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun c =>
  (“ (hand h ) ”
  &&  (IntArray.full c 15 h )))
  (fun c retval =>
  (“ (minimum h retval ) ”
  &&  (IntArray.full c 15 h )))
  F.
Definition solve_call : naive_C_Rules.Spec ([ * i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun c =>
  (“ (hand h ) ”
  &&  (IntArray.full c 15 h )))
  (fun c retval =>
  (“ (minimum h retval ) ”
  &&  (IntArray.full c 15 h )))
  F.
End WithCEnv.
End cards_solve.
End Specs.

Module FnPtrSpec.
Module cards_needed.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cards_needed" ) ) Specs.cards_needed.default.
End WithCEnv.
End cards_needed.
Module cards_try.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition try_body : Assertion :=
  func_ptr_spec ( &( "cards_try" ) ) Specs.cards_try.try_body.
Definition try_call : Assertion :=
  func_ptr_spec ( &( "cards_try" ) ) Specs.cards_try.try_call.
End WithCEnv.
End cards_try.
Module cards_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition solve_body : Assertion :=
  func_ptr_spec ( &( "cards_solve" ) ) Specs.cards_solve.solve_body.
Definition solve_call : Assertion :=
  func_ptr_spec ( &( "cards_solve" ) ) Specs.cards_solve.solve_call.
End WithCEnv.
End cards_solve.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition cards_try_sig : FuncSig := ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype.

Definition cards_try_try_body : naive_C_Rules.Spec cards_try_sig :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) =>
  (“ (hand h ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h )))
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h )))
  F.

Definition cards_try_try_call : naive_C_Rules.Spec cards_try_sig :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) =>
  (“ (hand h ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h )))
  (fun '((_ as c), ((_ as lo), ((_ as hi), ((_ as q), ((_ as a), ((_ as b), (_ as w))))))) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h )))
  F.

Definition cards_solve_sig : FuncSig := ([ * i32], i32)%ctype.

Definition cards_solve_solve_body : naive_C_Rules.Spec cards_solve_sig :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun c =>
  (“ (hand h ) ”
  &&  (IntArray.full c 15 h )))
  (fun c retval =>
  (“ (minimum h retval ) ”
  &&  (IntArray.full c 15 h )))
  F.

Definition cards_solve_solve_call : naive_C_Rules.Spec cards_solve_sig :=
  fun F =>
ALL (h: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun c =>
  (“ (hand h ) ”
  &&  (IntArray.full c 15 h )))
  (fun c retval =>
  (“ (minimum h retval ) ”
  &&  (IntArray.full c 15 h )))
  F.

End NamedFunctionSpecs.
