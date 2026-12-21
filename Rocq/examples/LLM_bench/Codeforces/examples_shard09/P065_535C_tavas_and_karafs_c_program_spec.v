From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P065_535C_tavas_and_karafs_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.
Module Export ProgramPredicates := P065_535C_tavas_and_karafs_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64;  * i64;  * i64;  * i64; i32;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (queries: (@list ((Z * Z) * Z))),
ALL (left_limits: (@list Z)),
ALL (times: (@list Z)),
ALL (maxima: (@list Z)),
HoareFun ([i64; i64;  * i64;  * i64;  * i64; i32;  * i64], void)%ctype
  (fun '((_ as A), ((_ as B), ((_ as ql), ((_ as qt), ((_ as qm), ((_ as n), (_ as out))))))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000))) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant)))))) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full_shape out n )))
  (fun '((_ as A), ((_ as B), ((_ as ql), ((_ as qt), ((_ as qm), ((_ as n), (_ as out))))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec A B queries result ) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full out n result )))
  F.
End WithCEnv.
End solver.
Module answer_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as l), ((_ as t), (_ as m))))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as l), ((_ as t), (_ as m))))) retval =>
  (“ ((-1) <= retval) ”
  &&  “ (retval <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) retval ) ”
  &&  emp))
  F.
End WithCEnv.
End answer_query.
Module range_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as l), (_ as r)))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= 2000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as l), (_ as r)))) retval =>
  (“ (retval = (((((A + ((l - 1 ) * B ) ) + A ) + ((r - 1 ) * B ) ) * ((r - l ) + 1 ) ) ÷ 2 )) ”
  &&  emp))
  F.
End WithCEnv.
End range_sum.
Module height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), (_ as i))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), (_ as i))) retval =>
  (“ (retval = (A + ((i - 1 ) * B ) )) ”
  &&  emp))
  F.
End WithCEnv.
End height.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module answer_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "answer_query" ) ) Specs.answer_query.default.
End WithCEnv.
End answer_query.
Module range_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "range_sum" ) ) Specs.range_sum.default.
End WithCEnv.
End range_sum.
Module height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "height" ) ) Specs.height.default.
End WithCEnv.
End height.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
