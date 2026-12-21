From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P091_1063D_candies_for_children_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.
Module Export ProgramPredicates := P091_1063D_candies_for_children_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as k)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  emp))
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as k)))) retval =>
  (“ (Spec n l r k retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module check.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64; i64; i64;  * i64], void)%ctype :=
  fun F =>
ALL (old_best: Z),
HoareFun ([i64; i64; i64; i64; i64; i64; i64;  * i64], void)%ctype
  (fun '((_ as L), ((_ as R_2), ((_ as q), ((_ as n), ((_ as x), ((_ as k), ((_ as add), (_ as best)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)))
  (fun '((_ as L), ((_ as R_2), ((_ as q), ((_ as n), ((_ as x), ((_ as k), ((_ as add), (_ as best)))))))) (_ : unit) =>
  (EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)))
  F.
End WithCEnv.
End check.
Module ceildiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (((retval - 1 ) * b ) < a) ”
  &&  “ (a <= (retval * b )) ”
  &&  emp))
  F.
End WithCEnv.
End ceildiv.
Module minll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ ((-1000000000000) <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (MinResult a b retval ) ”
  &&  emp))
  F.
End WithCEnv.
End minll.
Module maxll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ ((-1000000000000) <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (MaxResult a b retval ) ”
  &&  emp))
  F.
End WithCEnv.
End maxll.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module check.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check" ) ) Specs.check.default.
End WithCEnv.
End check.
Module ceildiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ceildiv" ) ) Specs.ceildiv.default.
End WithCEnv.
End ceildiv.
Module minll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minll" ) ) Specs.minll.default.
End WithCEnv.
End minll.
Module maxll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxll" ) ) Specs.maxll.default.
End WithCEnv.
End maxll.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
