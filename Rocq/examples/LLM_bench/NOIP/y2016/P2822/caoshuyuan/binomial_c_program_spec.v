From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Export binomial_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan.binomial_lib.
Module Export ProgramPredicates := binomial_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module combination_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 2001))], i32)%ctype :=
  fun F =>
ALL (k: Z),
ALL (table: (@list (@list Z))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 2001))], i32)%ctype
  (fun '((_ as n), ((_ as m), (_ as prefix))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (BinomialTable k 2000 table ) ”
  &&  “ forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001))) ”
  &&  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )))
  (fun '((_ as n), ((_ as m), (_ as prefix))) retval =>
  (“ (retval = (BinomialDivisibleCount (k) (n) (m))) ”
  &&  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )))
  F.
End WithCEnv.
End combination_query.
Module combination_table.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * (CT_array (i32) (Some 2001))], void)%ctype :=
  fun F =>
ALL (initial_table: (@list (@list Z))),
HoareFun ([i32;  * i32;  * (CT_array (i32) (Some 2001))], void)%ctype
  (fun '((_ as k), ((_ as row), (_ as prefix))) =>
  (“ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )))
  (fun '((_ as k), ((_ as row), (_ as prefix))) (_ : unit) =>
  (EX (r: (@list Z))  (table: (@list (@list Z))) ,
  “ (BinomialTable k 2000 table ) ”
  &&  “ forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) r )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )))
  F.
End WithCEnv.
End combination_table.
End Specs.

Module FnPtrSpec.
Module combination_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "combination_query" ) ) Specs.combination_query.default.
End WithCEnv.
End combination_query.
Module combination_table.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "combination_table" ) ) Specs.combination_table.default.
End WithCEnv.
End combination_table.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
