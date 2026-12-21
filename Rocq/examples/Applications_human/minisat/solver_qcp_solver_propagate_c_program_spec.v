From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export solver_qcp_solver_propagate_c_program.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Module Export ProgramPredicates := solver_qcp_solver_propagate_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_reducedb.default.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_propagate.default.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t";  * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_analyze.default.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32;  * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], i8)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_simplify.default.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_remove.default.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition clause_new_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32; i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_new.clause_new_spec.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_clause_decay.default.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_clause_bump.default.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_var_decay.default.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_var_bump.default.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; (CT_basic CT_float)], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_select.default.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_unassigned.default.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_assigned.default.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_update.default.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32],  * struct "vecp_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_read_wlist.default.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_dlevel.default.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_read_lit.default.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_is_lit.default.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_from_lit.default.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_learnt.default.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_begin.default.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_size.default.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.minisat_simpdb_props_after_propagation.default.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition setnvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition addclause_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_new_spec : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition bounded_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.bounded_index.
Definition zero_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.zero_index.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.original.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition bounded : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.bounded.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.original.
Definition sentinel : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_new.default.
End WithCEnv.
End veci_new.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_budget_to_int.default.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.irand.default.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double)], (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.drand.default.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32; i32; i32;  * i32],  * struct "vecp_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_vecp_array_grow.default.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32; i32; i32;  * i32],  * (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_double_array_grow.default.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32;  * i32],  * i8)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_char_array_grow.default.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32; i32; i32;  * i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_ptr_array_grow.default.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_int_array_grow.default.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_clause_free.default.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_clause_alloc.default.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_solver_alloc.default.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.pow.default.
End WithCEnv.
End pow.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32;  * i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End Specs.

Module FnPtrSpec.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_reducedb.default.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_propagate.default.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_analyze.default.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.enqueue.default.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_simplify.default.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_remove.default.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition clause_new_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_new.clause_new_spec.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_clause_decay.default.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_clause_bump.default.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_var_decay.default.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_var_bump.default.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_select.default.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_unassigned.default.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_assigned.default.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_update.default.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_read_wlist.default.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_dlevel.default.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_read_lit.default.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_is_lit.default.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_from_lit.default.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_learnt.default.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_begin.default.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_size.default.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.minisat_simpdb_props_after_propagation.default.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition setnvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition addclause_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition solver_new_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition bounded_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.bounded_index.
Definition zero_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.zero_index.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.original.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition bounded : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.bounded.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.original.
Definition sentinel : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_new.default.
End WithCEnv.
End veci_new.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_budget_to_int.default.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.irand.default.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.drand.default.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_vecp_array_grow.default.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_double_array_grow.default.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_char_array_grow.default.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_ptr_array_grow.default.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_int_array_grow.default.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_clause_free.default.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_clause_alloc.default.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_solver_alloc.default.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.pow.default.
End WithCEnv.
End pow.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_solver_propagate_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
