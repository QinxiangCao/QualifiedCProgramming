From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.CDCL Require Export CDCL_qcp_c_program.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Module Export ProgramPredicates := CDCL_qcp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module qcpsat_fill_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as value))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as value))) (_ : unit) =>
  ((IntArray.full a n ((@repeat_Z Z) (value) (n)) )))
  F.
End WithCEnv.
End qcpsat_fill_ints.
Module cdcl_solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype :=
  fun F_2 =>
ALL (F: cnf),
ALL (original_count: Z),
ALL (snap: dense_snapshot),
ALL (ranks: (Z -> (@option nat))),
ALL (values: Z),
ALL (reasons: Z),
ALL (levels: Z),
ALL (states: Z),
ALL (true_counts: Z),
ALL (unassigned: Z),
ALL (row_table: Z),
ALL (n: Z),
ALL (live: Z),
ALL (cap: Z),
HoareFun ([ * struct "sat_data"], i32)%ctype
  (fun s =>
  (“ (cnf_wf n F ) ”
  &&  (solver_input_core s F original_count snap ranks values reasons levels states true_counts unassigned row_table n live cap )))
  (fun s retval =>
(orp
  (EX (J: Assignment) ,
  “ (retval = 1) ”
  &&  “ (models J F ) ”
  &&  (solver_sat_arm_core s F original_count snap ranks values reasons levels states true_counts unassigned row_table n live cap J ))
(orp
  (“ (retval = 0) ”
  &&  “ (cnf_unsat n F ) ”
  &&  (solver_unsat_arm_core s F original_count snap ranks values reasons levels states true_counts unassigned row_table n live cap ))
  (“ (retval = (-2)) ”
  &&  (solver_capacity_exhausted_arm_core s F original_count snap ranks values reasons levels states true_counts unassigned row_table n live cap )))))
  F_2.
End WithCEnv.
End cdcl_solver.
Module decide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype :=
  fun F_2 =>
ALL (F: cnf),
ALL (original_count: Z),
ALL (snap: dense_snapshot),
ALL (ranks: (Z -> (@option nat))),
ALL (logical_dl: Z),
ALL (values: Z),
ALL (reasons: Z),
ALL (levels: Z),
ALL (states: Z),
ALL (true_counts: Z),
ALL (unassigned: Z),
ALL (row_table: Z),
ALL (n: Z),
ALL (live: Z),
ALL (cap: Z),
HoareFun ([ * struct "sat_data"], i32)%ctype
  (fun s =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= logical_dl) ”
  &&  “ (logical_dl <= n) ”
  &&  “ (0 <= original_count) ”
  &&  “ (original_count <= live) ”
  &&  “ (0 <= live) ”
  &&  “ (live <= cap) ”
  &&  “ (coherent_snapshot F n live original_count snap ) ”
  &&  “ (stable_search_facts n snap ranks logical_dl ) ”
  &&  “ (decision_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap )))
  (fun s retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ (model_ready n (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap ))
  (EX (final_snap: dense_snapshot)  (final_ranks: (Z -> (@option nat))) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (coherent_snapshot F n live original_count final_snap ) ”
  &&  “ (stable_search_facts n final_snap final_ranks (logical_dl + 1 ) ) ”
  &&  “ (bcp_ready (cdcl_view_of_snapshot (n) (final_snap) (final_ranks) ((logical_dl + 1 ))) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap (logical_dl + 1 ) final_snap ))))
  F_2.
End WithCEnv.
End decide.
Module backtrack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "sat_data"], void)%ctype :=
  fun F_2 =>
ALL (F: cnf),
ALL (original_count: Z),
ALL (start_snap: dense_snapshot),
ALL (conflict_snap: dense_snapshot),
ALL (snap: dense_snapshot),
ALL (start_ranks: (Z -> (@option nat))),
ALL (conflict_ranks: (Z -> (@option nat))),
ALL (ranks: (Z -> (@option nat))),
ALL (conflict_dl: Z),
ALL (last: Z),
ALL (learned: (@list literal)),
ALL (values: Z),
ALL (reasons: Z),
ALL (levels: Z),
ALL (states: Z),
ALL (true_counts: Z),
ALL (unassigned: Z),
ALL (row_table: Z),
ALL (n: Z),
ALL (live: Z),
ALL (cap: Z),
HoareFun ([i32;  * struct "sat_data"], void)%ctype
  (fun '((_ as back_dl), (_ as s)) =>
  (“ (0 <= back_dl) ”
  &&  “ (back_dl < conflict_dl) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= original_count) ”
  &&  “ (original_count <= live) ”
  &&  “ (0 <= live) ”
  &&  “ (live <= cap) ”
  &&  “ (coherent_snapshot F n live original_count snap ) ”
  &&  “ (stable_search_facts n conflict_snap conflict_ranks conflict_dl ) ”
  &&  (backjump_state s F original_count start_snap conflict_snap snap start_ranks conflict_ranks ranks conflict_dl back_dl last learned values reasons levels states true_counts unassigned row_table n live cap )))
  (fun '((_ as back_dl), (_ as s)) (_ : unit) =>
  (EX (final_snap: dense_snapshot)  (final_ranks: (Z -> (@option nat))) ,
  “ (coherent_snapshot F n live original_count final_snap ) ”
  &&  “ (stable_search_facts n final_snap final_ranks back_dl ) ”
  &&  “ (bcp_ready (cdcl_view_of_snapshot (n) (final_snap) (final_ranks) (back_dl)) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap back_dl final_snap )))
  F_2.
End WithCEnv.
End backtrack.
Module bcp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sat_data"], i32)%ctype :=
  fun F_2 =>
ALL (F: cnf),
ALL (original_count: Z),
ALL (snap: dense_snapshot),
ALL (ranks: (Z -> (@option nat))),
ALL (logical_dl: Z),
ALL (values: Z),
ALL (reasons: Z),
ALL (levels: Z),
ALL (states: Z),
ALL (true_counts: Z),
ALL (unassigned: Z),
ALL (row_table: Z),
ALL (n: Z),
ALL (live: Z),
ALL (cap: Z),
HoareFun ([ * struct "sat_data"], i32)%ctype
  (fun s =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= original_count) ”
  &&  “ (original_count <= live) ”
  &&  “ (0 <= live) ”
  &&  “ (live <= cap) ”
  &&  “ (coherent_snapshot F n live original_count snap ) ”
  &&  “ (stable_search_facts n snap ranks logical_dl ) ”
  &&  “ (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap )))
  (fun s retval =>
(orp
  (EX (snap1: dense_snapshot)  (ranks1: (Z -> (@option nat))) ,
  “ (coherent_snapshot F n live original_count snap1 ) ”
  &&  “ (stable_search_facts n snap1 ranks1 logical_dl ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < live) ”
  &&  “ (learning_ready_conflict (cdcl_view_of_snapshot (n) (snap1) (ranks1) (logical_dl)) retval ) ”
  &&  (propagation_result s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap1 ranks1 ))
  (EX (snap1_2: dense_snapshot)  (ranks1_2: (Z -> (@option nat))) ,
  “ (coherent_snapshot F n live original_count snap1_2 ) ”
  &&  “ (stable_search_facts n snap1_2 ranks1_2 logical_dl ) ”
  &&  “ (retval = (-1)) ”
  &&  “ (propagation_quiescent (cdcl_view_of_snapshot (n) (snap1_2) (ranks1_2) (logical_dl)) ) ”
  &&  (solver_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap1_2 ))))
  F_2.
End WithCEnv.
End bcp.
Module conflict_analysis.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * struct "sat_data"], i32)%ctype :=
  fun F =>
ALL (row: (@list Z)),
ALL (snap: dense_snapshot),
ALL (ranks: (Z -> (@option nat))),
ALL (logical_dl: Z),
ALL (n: Z),
ALL (v_data: Z),
ALL (levels: Z),
HoareFun ([ * i32;  * struct "sat_data"], i32)%ctype
  (fun '((_ as clause), (_ as s)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (row_wf n row ) ”
  &&  “ (clause_vars_assigned (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) (dense_decode (row)) ) ”
  &&  (conflict_levels_rep s clause n v_data levels row snap )))
  (fun '((_ as clause), (_ as s)) retval =>
(orp
  (EX (max1: Z)  (max2: Z) ,
  “ (top_two_levels_exact (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) row n max1 max2 ) ”
  &&  “ (max1 = (-1)) ”
  &&  “ (retval = (-1)) ”
  &&  (conflict_levels_rep s clause n v_data levels row snap ))
(orp
  (EX (max1_2: Z)  (max2_2: Z) ,
  “ (top_two_levels_exact (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) row n max1_2 max2_2 ) ”
  &&  “ (max1_2 <> (-1)) ”
  &&  “ (max2_2 = (-1)) ”
  &&  “ (retval = 0) ”
  &&  (conflict_levels_rep s clause n v_data levels row snap ))
  (EX (max1_3: Z)  (max2_3: Z) ,
  “ (top_two_levels_exact (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) row n max1_3 max2_3 ) ”
  &&  “ (max1_3 <> (-1)) ”
  &&  “ (max2_3 <> (-1)) ”
  &&  “ (retval = max2_3) ”
  &&  (conflict_levels_rep s clause n v_data levels row snap )))))
  F.
End WithCEnv.
End conflict_analysis.
Module clause_learning.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "sat_data"],  * i32)%ctype :=
  fun F_2 =>
ALL (F: cnf),
ALL (original_count: Z),
ALL (snap: dense_snapshot),
ALL (ranks: (Z -> (@option nat))),
ALL (logical_dl: Z),
ALL (values: Z),
ALL (reasons: Z),
ALL (levels: Z),
ALL (states: Z),
ALL (true_counts: Z),
ALL (unassigned: Z),
ALL (row_table: Z),
ALL (n: Z),
ALL (live: Z),
ALL (cap: Z),
HoareFun ([i32;  * struct "sat_data"],  * i32)%ctype
  (fun '((_ as wi), (_ as s)) =>
  (“ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= original_count) ”
  &&  “ (original_count <= live) ”
  &&  “ (0 <= wi) ”
  &&  “ (wi < live) ”
  &&  “ (0 <= live) ”
  &&  “ (live <= cap) ”
  &&  “ (0 < logical_dl) ”
  &&  “ (coherent_snapshot F n live original_count snap ) ”
  &&  “ (stable_search_facts n snap ranks logical_dl ) ”
  &&  “ (learning_ready_conflict (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) wi ) ”
  &&  (learning_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap )))
  (fun '((_ as wi), (_ as s)) retval =>
  (EX (learned_row: (@list Z)) ,
  “ (row_wf n learned_row ) ”
  &&  “ (current_learning_exit_cert F (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)) (dense_decode (learned_row)) ) ”
  &&  (learning_state s values reasons levels states true_counts unassigned row_table n live cap logical_dl snap )
  **  (IntArray.full retval n learned_row )))
  F_2.
End WithCEnv.
End clause_learning.
Module clause_resolution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * struct "sat_data"],  * i32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32;  * i32;  * struct "sat_data"],  * i32)%ctype
  (fun '((_ as wi), ((_ as wj), (_ as s))) =>
  (“ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (row_wf n left ) ”
  &&  “ (row_wf n right ) ”
  &&  ((&(((RE_const (s) (FET_struct "sat_data"))) ->ₛ "v_size")) # Int  |-> n)
  **  (IntArray.full wi n left )
  **  (IntArray.full wj n right )))
  (fun '((_ as wi), ((_ as wj), (_ as s))) retval =>
  (“ (row_wf n (dense_cancel_union (left) (right)) ) ”
  &&  ((&(((RE_const (s) (FET_struct "sat_data"))) ->ₛ "v_size")) # Int  |-> n)
  **  (resolution_rows_rep wi wj retval n left right )))
  F.
End WithCEnv.
End clause_resolution.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_fatal.default.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_free_row.default.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.Specs.qcpsat_alloc_row.default.
End WithCEnv.
End qcpsat_alloc_row.
End Specs.

Module FnPtrSpec.
Module qcpsat_fill_ints.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcpsat_fill_ints" ) ) Specs.qcpsat_fill_ints.default.
End WithCEnv.
End qcpsat_fill_ints.
Module cdcl_solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cdcl_solver" ) ) Specs.cdcl_solver.default.
End WithCEnv.
End cdcl_solver.
Module decide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "decide" ) ) Specs.decide.default.
End WithCEnv.
End decide.
Module backtrack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "backtrack" ) ) Specs.backtrack.default.
End WithCEnv.
End backtrack.
Module bcp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "bcp" ) ) Specs.bcp.default.
End WithCEnv.
End bcp.
Module conflict_analysis.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "conflict_analysis" ) ) Specs.conflict_analysis.default.
End WithCEnv.
End conflict_analysis.
Module clause_learning.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_learning" ) ) Specs.clause_learning.default.
End WithCEnv.
End clause_learning.
Module clause_resolution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_resolution" ) ) Specs.clause_resolution.default.
End WithCEnv.
End clause_resolution.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_fatal.default.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_free_row.default.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program_spec.FnPtrSpec.qcpsat_alloc_row.default.
End WithCEnv.
End qcpsat_alloc_row.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsat_data : @RecordLayoutsat_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_data : @RecordLayoutclause_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_data : @RecordLayoutvar_data CEnv CDCL_qcp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
