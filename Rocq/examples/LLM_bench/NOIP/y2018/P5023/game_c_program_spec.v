From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5023 Require Export game_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5023.game_lib.
Module Export ProgramPredicates := game_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_fillings.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
ALL (n0: Z),
ALL (m0: Z),
ALL (de: (@list (@list Z))),
ALL (em: (@list (@list (@list Z)))),
ALL (ee: (@list (@list (@list Z)))),
ALL (cu: (@list (@list Z))),
ALL (nx: (@list (@list Z))),
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (n = n0) ”
  &&  “ (m = m0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  (IntArray2.full ( &( "degree" ) ) 8 256 de )
  **  (IntArray3.full ( &( "edge_mask" ) ) 8 256 256 em )
  **  (IntArray3.full ( &( "edge_equal" ) ) 8 256 256 ee )
  **  (IntArray2.full ( &( "current" ) ) 8 256 cu )
  **  (IntArray2.full ( &( "next_count" ) ) 8 256 nx )))
  (fun '((_ as n), (_ as m)) retval =>
  (EX (de1: (@list (@list Z)))  (em1: (@list (@list (@list Z))))  (ee1: (@list (@list (@list Z))))  (cu1: (@list (@list Z)))  (nx1: (@list (@list Z))) ,
  “ (game_spec n0 m0 retval ) ”
  &&  (IntArray2.full ( &( "degree" ) ) 8 256 de1 )
  **  (IntArray3.full ( &( "edge_mask" ) ) 8 256 256 em1 )
  **  (IntArray3.full ( &( "edge_equal" ) ) 8 256 256 ee1 )
  **  (IntArray2.full ( &( "current" ) ) 8 256 cu1 )
  **  (IntArray2.full ( &( "next_count" ) ) 8 256 nx1 )))
  F.
End WithCEnv.
End count_fillings.
Module build_transitions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (_ : Inhabited (@list (@list Z))),
ALL (de: (@list (@list Z))),
ALL (em: (@list (@list (@list Z)))),
ALL (ee: (@list (@list (@list Z)))),
HoareFun ([i32], void)%ctype
  (fun n =>
  (“ (2 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength (@list Z)) (de)) = 8) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 8)) -> (((@Zlength Z) ((Znth r de inhabitant))) = 256)) ”
  &&  “ (((@Zlength (@list (@list Z))) (em)) = 8) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 8)) -> ((((@Zlength (@list Z)) ((Znth p em inhabitant))) = 256) /\ forall (r : Z), (((0 <= r) /\ (r < 256)) -> (((@Zlength Z) ((Znth r (Znth p em inhabitant) inhabitant))) = 256)))) ”
  &&  “ (((@Zlength (@list (@list Z))) (ee)) = 8) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 8)) -> ((((@Zlength (@list Z)) ((Znth p ee inhabitant))) = 256) /\ forall (r : Z), (((0 <= r) /\ (r < 256)) -> (((@Zlength Z) ((Znth r (Znth p ee inhabitant) inhabitant))) = 256)))) ”
  &&  (IntArray2.full ( &( "degree" ) ) 8 256 de )
  **  (IntArray3.full ( &( "edge_mask" ) ) 8 256 256 em )
  **  (IntArray3.full ( &( "edge_equal" ) ) 8 256 256 ee )))
  (fun n (_ : unit) =>
  (EX (de1: (@list (@list Z)))  (em1: (@list (@list (@list Z))))  (ee1: (@list (@list (@list Z)))) ,
  “ (game_table_prefix n n 0 (-1) de1 em1 ee1 ) ”
  &&  (IntArray2.full ( &( "degree" ) ) 8 256 de1 )
  **  (IntArray3.full ( &( "edge_mask" ) ) 8 256 256 em1 )
  **  (IntArray3.full ( &( "edge_equal" ) ) 8 256 256 ee1 )))
  F.
End WithCEnv.
End build_transitions.
Module power_mod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i32], i64)%ctype :=
  fun F =>
ALL (b: Z),
ALL (k: Z),
HoareFun ([i64; i32], i64)%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (“ (base = b) ”
  &&  “ (exponent = k) ”
  &&  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 1000000) ”
  &&  emp))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (retval = (game_power (b) (k))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  emp))
  F.
End WithCEnv.
End power_mod.
End Specs.

Module FnPtrSpec.
Module count_fillings.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_fillings" ) ) Specs.count_fillings.default.
End WithCEnv.
End count_fillings.
Module build_transitions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_transitions" ) ) Specs.build_transitions.default.
End WithCEnv.
End build_transitions.
Module power_mod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "power_mod" ) ) Specs.power_mod.default.
End WithCEnv.
End power_mod.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
