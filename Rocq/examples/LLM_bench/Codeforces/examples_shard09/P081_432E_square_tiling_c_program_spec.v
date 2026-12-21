From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P081_432E_square_tiling_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P081_432E_square_tiling_lib.
Module Export ProgramPredicates := P081_432E_square_tiling_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i8], void)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i8], void)%ctype
  (fun '((_ as n), ((_ as m), (_ as g))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  (CharArray.full_shape g (n * m ) )))
  (fun '((_ as n), ((_ as m), (_ as g))) (_ : unit) =>
  (EX (out: (@list (@list Z))) ,
  “ (Spec n m out ) ”
  &&  (CharArray.full g (n * m ) ((@concat Z) (out)) )))
  F.
End WithCEnv.
End solver.
Module can_place.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i32; i8], i32)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i32; i8], i32)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as s), (_ as c))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as s), (_ as c))))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (CanPlace flat n m i j s c ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))
  (“ (retval = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))))
  F.
End WithCEnv.
End can_place.
Module cell_colour.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i8], i8)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i8], i8)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as left_override)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as left_override)))))) retval =>
  (“ (LeastLegalColor flat n m i j left_override retval ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  F.
End WithCEnv.
End cell_colour.
Module conflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i8; i8], i32)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i8; i8], i32)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as c), (_ as left_override))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as c), (_ as left_override))))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))
  (“ (retval = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))))
  F.
End WithCEnv.
End conflicts.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module can_place.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "can_place" ) ) Specs.can_place.default.
End WithCEnv.
End can_place.
Module cell_colour.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cell_colour" ) ) Specs.cell_colour.default.
End WithCEnv.
End cell_colour.
Module conflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "conflicts" ) ) Specs.conflicts.default.
End WithCEnv.
End conflicts.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
