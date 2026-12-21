From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key Require Export priority_queue_decrease_key_c_program.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Module Export ProgramPredicates := priority_queue_decrease_key_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_pop.default.
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_update_or_push.default.
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_decrease_key.default.
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_push.default.
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_down.default.
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_up.default.
End WithCEnv.
End pqdk_sift_up.
End Specs.

Module FnPtrSpec.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_pop.default.
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_update_or_push.default.
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_decrease_key.default.
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_push.default.
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_sift_down.default.
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_sift_up.default.
End WithCEnv.
End pqdk_sift_up.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
