From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Export P1065_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1065.P1065_lib.
Module Export ProgramPredicates := P1065_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module schedule_job_operations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * (CT_array (i32) (Some 20));  * (CT_array (i32) (Some 20));  * i32;  * i32;  * (CT_array (i32) (Some 8000))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (orders: (@list Z)),
ALL (machine_table: (@list (@list Z))),
ALL (duration_table: (@list (@list Z))),
ALL (initial_ops: (@list Z)),
ALL (initial_finishes: (@list Z)),
ALL (initial_events: (@list (@list Z))),
HoareFun ([i32; i32;  * i32;  * (CT_array (i32) (Some 20));  * (CT_array (i32) (Some 20));  * i32;  * i32;  * (CT_array (i32) (Some 8000))], i32)%ctype
  (fun '((_ as machine_count), ((_ as job_count), ((_ as order), ((_ as machines), ((_ as durations), ((_ as next_operation), ((_ as job_finish), (_ as busy)))))))) =>
  (“ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20))) ”
  &&  “ forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0))) ”
  &&  “ forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0)) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 initial_ops )
  **  (IntArray.full job_finish 20 initial_finishes )
  **  (IntArray2.full busy 20 8000 initial_events )))
  (fun '((_ as machine_count), ((_ as job_count), ((_ as order), ((_ as machines), ((_ as durations), ((_ as next_operation), ((_ as job_finish), (_ as busy)))))))) retval =>
  (EX (ops: (@list Z))  (finishes: (@list Z))  (events: (@list (@list Z))) ,
  “ (ScheduleResult orders machine_table duration_table (machine_count * job_count ) retval ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )))
  F.
End WithCEnv.
End schedule_job_operations.
Module reserve_machine_time.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 8000)); i32; i32; i32], void)%ctype :=
  fun F =>
ALL (events: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 8000)); i32; i32; i32], void)%ctype
  (fun '((_ as busy), ((_ as machine), ((_ as start), (_ as finish)))) =>
  (“ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= finish) ”
  &&  “ (finish <= 8000) ”
  &&  (IntArray2.full busy 20 8000 events )))
  (fun '((_ as busy), ((_ as machine), ((_ as start), (_ as finish)))) (_ : unit) =>
  (EX (after: (@list (@list Z))) ,
  “ (ReservedInterval events after machine start finish ) ”
  &&  (IntArray2.full busy 20 8000 after )))
  F.
End WithCEnv.
End reserve_machine_time.
Module find_earliest_finish.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 8000)); i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (events: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 8000)); i32; i32; i32; i32], i32)%ctype
  (fun '((_ as busy), ((_ as machine), ((_ as ready), ((_ as duration), (_ as latest_finish))))) =>
  (“ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= ready) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 20) ”
  &&  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= 8000) ”
  &&  “ (AvailableFinish events machine ready duration latest_finish ) ”
  &&  (IntArray2.full busy 20 8000 events )))
  (fun '((_ as busy), ((_ as machine), ((_ as ready), ((_ as duration), (_ as latest_finish))))) retval =>
  (“ ((ready + duration ) <= retval) ”
  &&  “ (retval <= latest_finish) ”
  &&  “ (EarliestFinish events machine ready duration retval ) ”
  &&  (IntArray2.full busy 20 8000 events )))
  F.
End WithCEnv.
End find_earliest_finish.
End Specs.

Module FnPtrSpec.
Module schedule_job_operations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "schedule_job_operations" ) ) Specs.schedule_job_operations.default.
End WithCEnv.
End schedule_job_operations.
Module reserve_machine_time.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reserve_machine_time" ) ) Specs.reserve_machine_time.default.
End WithCEnv.
End reserve_machine_time.
Module find_earliest_finish.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "find_earliest_finish" ) ) Specs.find_earliest_finish.default.
End WithCEnv.
End find_earliest_finish.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
