From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export vec_qcp_c_program.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Module Export ProgramPredicates := vec_qcp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_new.default.
End WithCEnv.
End veci_new.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32;  * i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End Specs.

Module FnPtrSpec.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_new.default.
End WithCEnv.
End veci_new.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
