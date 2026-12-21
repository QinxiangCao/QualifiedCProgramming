From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.CDCL Require Export CDCL_qcp_backtrack_c_program.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Module Export ProgramPredicates := CDCL_qcp_backtrack_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module qcpsat_fill_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.qcpsat_fill_ints.default.
End WithCEnv.
End qcpsat_fill_ints.
Module cdcl_solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.cdcl_solver.default.
End WithCEnv.
End cdcl_solver.
Module decide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.decide.default.
End WithCEnv.
End decide.
Module backtrack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "sat_data"], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.backtrack.default.
End WithCEnv.
End backtrack.
Module bcp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.bcp.default.
End WithCEnv.
End bcp.
Module conflict_analysis.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * struct "sat_data"], i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.conflict_analysis.default.
End WithCEnv.
End conflict_analysis.
Module clause_learning.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "sat_data"],  * i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.clause_learning.default.
End WithCEnv.
End clause_learning.
Module clause_resolution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * struct "sat_data"],  * i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.Specs.clause_resolution.default.
End WithCEnv.
End clause_resolution.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_fatal.default.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_free_row.default.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_alloc_row.default.
End WithCEnv.
End qcpsat_alloc_row.
End Specs.

Module FnPtrSpec.
Module qcpsat_fill_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.qcpsat_fill_ints.default.
End WithCEnv.
End qcpsat_fill_ints.
Module cdcl_solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.cdcl_solver.default.
End WithCEnv.
End cdcl_solver.
Module decide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.decide.default.
End WithCEnv.
End decide.
Module backtrack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.backtrack.default.
End WithCEnv.
End backtrack.
Module bcp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.bcp.default.
End WithCEnv.
End bcp.
Module conflict_analysis.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.conflict_analysis.default.
End WithCEnv.
End conflict_analysis.
Module clause_learning.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.clause_learning.default.
End WithCEnv.
End clause_learning.
Module clause_resolution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_c_program_spec.FnPtrSpec.clause_resolution.default.
End WithCEnv.
End clause_resolution.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_fatal.default.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_free_row.default.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_alloc_row.default.
End WithCEnv.
End qcpsat_alloc_row.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_backtrack_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
