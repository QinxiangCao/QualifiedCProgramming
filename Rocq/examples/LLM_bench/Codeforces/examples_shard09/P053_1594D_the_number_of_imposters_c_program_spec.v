From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P053_1594D_the_number_of_imposters_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_lib.
Module Export ProgramPredicates := P053_1594D_the_number_of_imposters_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (comments: (@list ((Z * Z) * Z))),
ALL (comment_sources: (@list Z)),
ALL (comment_targets: (@list Z)),
ALL (comment_kinds: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as comment_u), ((_ as comment_v), ((_ as comment_diff), ((_ as head), ((_ as nxt), ((_ as to), ((_ as wt), ((_ as color), (_ as stack_))))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (m <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1)))) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as comment_u), ((_ as comment_v), ((_ as comment_diff), ((_ as head), ((_ as nxt), ((_ as to), ((_ as wt), ((_ as color), (_ as stack_))))))))))) retval =>
  (“ (Spec n comments retval ) ”
  &&  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
