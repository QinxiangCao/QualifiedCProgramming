From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P010_48A_rock_paper_scissors_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.
Module Export ProgramPredicates := P010_48A_rock_paper_scissors_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i8) (Some 16))], i8)%ctype :=
  fun F =>
ALL (players: (@list (@list Z))),
ALL (game_mem: (@list (@list (@option Z)))),
HoareFun ([ * (CT_array (i8) (Some 16))], i8)%ctype
  (fun g =>
  (“ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  (fun g retval =>
  (EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (retval = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  F.
End WithCEnv.
End solver.
Module beats.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i8) (Some 16)); i32; i32], i32)%ctype :=
  fun F =>
ALL (players: (@list (@list Z))),
ALL (game_mem: (@list (@list (@option Z)))),
HoareFun ([ * (CT_array (i8) (Some 16)); i32; i32], i32)%ctype
  (fun '((_ as g), ((_ as ia), (_ as ib))) =>
  (“ (0 <= ia) ”
  &&  “ (ia < 3) ”
  &&  “ (0 <= ib) ”
  &&  “ (ib < 3) ”
  &&  “ (ia <> ib) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  (fun '((_ as g), ((_ as ia), (_ as ib))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  F.
End WithCEnv.
End beats.
Module strncat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncat.default.
End WithCEnv.
End strncat.
Module strcat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcat.default.
End WithCEnv.
End strcat.
Module strncpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncpy.default.
End WithCEnv.
End strncpy.
Module strcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcpy.default.
End WithCEnv.
End strcpy.
Module strncmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncmp.default.
End WithCEnv.
End strncmp.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcmp.default.
End WithCEnv.
End strcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strchr.default.
End WithCEnv.
End strchr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memchr.default.
End WithCEnv.
End memchr.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memset.default.
End WithCEnv.
End memset.
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memmove.default.
End WithCEnv.
End memmove.
Module memcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memcpy.default.
End WithCEnv.
End memcpy.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strlen.default.
End WithCEnv.
End strlen.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module beats.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "beats" ) ) Specs.beats.default.
End WithCEnv.
End beats.
Module strncat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncat.default.
End WithCEnv.
End strncat.
Module strcat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcat.default.
End WithCEnv.
End strcat.
Module strncpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncpy.default.
End WithCEnv.
End strncpy.
Module strcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcpy.default.
End WithCEnv.
End strcpy.
Module strncmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncmp.default.
End WithCEnv.
End strncmp.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcmp.default.
End WithCEnv.
End strcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strchr.default.
End WithCEnv.
End strchr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memchr.default.
End WithCEnv.
End memchr.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memset.default.
End WithCEnv.
End memset.
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memmove.default.
End WithCEnv.
End memmove.
Module memcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memcpy.default.
End WithCEnv.
End memcpy.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strlen.default.
End WithCEnv.
End strlen.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
