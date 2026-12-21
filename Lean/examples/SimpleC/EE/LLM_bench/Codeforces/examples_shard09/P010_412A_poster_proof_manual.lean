import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option maxHeartbeats 400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem row_split (out t n:Int) (rows:List (List Int)) (d:List Int) (hl:Zlength rows=3*n) (ht:0≤t ∧ t<3*n):
    naive_C_Rules.CharArray2.full out (3*n) 8 rows |--
      naive_C_Rules.CharArray.full (out+t*8) 8 (Znth t rows d) **
      naive_C_Rules.CharArray2.missing_i out t 0 (3*n) 8 rows:=by
  have hh:=naive_C_Rules.CharArray2.full_split_to_missing_i out t (3*n) 8 rows ht
  change naive_C_Rules.CharArray2.full out (3*n) 8 rows |--
    naive_C_Rules.CharArray.full (out+t*8*1) 8 (Znth t rows []) **
    naive_C_Rules.CharArray2.missing_i out t 0 (3*n) 8 rows at hh
  rw[Znth_indep rows t [] d (by omega)] at hh
  simpa only[Int.mul_one] using hh
theorem row_merge (out t n:Int) (rows:List (List Int)) (after:List Int) (ht:0≤t ∧ t<3*n):
    naive_C_Rules.CharArray.full (out+t*8) 8 after **
      naive_C_Rules.CharArray2.missing_i out t 0 (3*n) 8 rows |--
      naive_C_Rules.CharArray2.full out (3*n) 8 (replace_Znth t after rows):=by
  have hh:=naive_C_Rules.CharArray2.missing_i_merge_to_full out t (3*n) 8 rows after ht
  change naive_C_Rules.CharArray.full (out+t*8*1) 8 after **
    naive_C_Rules.CharArray2.missing_i out t 0 (3*n) 8 rows |--
    naive_C_Rules.CharArray2.full out (3*n) 8 (replace_Znth t after rows) at hh
  simpa only[Int.mul_one] using hh

private noncomputable def canonical_write_left_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge LeftAction before after) ”
  &&  (naive_C_Rules.CharArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge LeftAction before ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))) = 8) ”
  &&  emp
)

theorem proof_of_write_left_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.write_left_return_wit_1 := by
  change canonical_write_left_return_wit_1
  unfold canonical_write_left_return_wit_1
  left
  intro before dst H1
  intro state hh
  have hslot:=slot_left before H1
  have hsp :
    (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))
    |-- (naive_C_Rules.CharArray.full dst 8 ((replace_Znth 4 0 (replace_Znth 3 84 (replace_Znth 2 70 (replace_Znth 1 69 (replace_Znth 0 76 before))))))) := by
    cancel
  have hp0 : (((@Zlength Int) (((replace_Znth 4 0 (replace_Znth 3 84 (replace_Znth 2 70 (replace_Znth 1 69 (replace_Znth 0 76 before)))))))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (ActionSlotBridge LeftAction before ((replace_Znth 4 0 (replace_Znth 3 84 (replace_Znth 2 70 (replace_Znth 1 69 (replace_Znth 0 76 before))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth 4 0 (replace_Znth 3 84 (replace_Znth 2 70 (replace_Znth 1 69 (replace_Znth 0 76 before))))),hp0,hp1,hsp state hh⟩

private noncomputable def canonical_write_right_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge RightAction before after) ”
  &&  (naive_C_Rules.CharArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge RightAction before ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before))))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))) = 8) ”
  &&  emp
)

theorem proof_of_write_right_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.write_right_return_wit_1 := by
  change canonical_write_right_return_wit_1
  unfold canonical_write_right_return_wit_1
  left
  intro before dst H1
  intro state hh
  have hslot:=slot_right before H1
  have hsp :
    (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))
    |-- (naive_C_Rules.CharArray.full dst 8 ((replace_Znth 5 0 (replace_Znth 4 84 (replace_Znth 3 72 (replace_Znth 2 71 (replace_Znth 1 73 (replace_Znth 0 82 before)))))))) := by
    cancel
  have hp0 : (((@Zlength Int) (((replace_Znth 5 0 (replace_Znth 4 84 (replace_Znth 3 72 (replace_Znth 2 71 (replace_Znth 1 73 (replace_Znth 0 82 before))))))))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (ActionSlotBridge RightAction before ((replace_Znth 5 0 (replace_Znth 4 84 (replace_Znth 3 72 (replace_Znth 2 71 (replace_Znth 1 73 (replace_Znth 0 82 before)))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth 5 0 (replace_Znth 4 84 (replace_Znth 3 72 (replace_Znth 2 71 (replace_Znth 1 73 (replace_Znth 0 82 before)))))),hp0,hp1,hsp state hh⟩

private noncomputable def canonical_write_print_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge (PrintAction (ch)) before after) ”
  &&  (naive_C_Rules.CharArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge (PrintAction (ch)) before ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before))))))))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))) = 8) ”
  &&  emp
)

theorem proof_of_write_print_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.write_print_return_wit_1 := by
  change canonical_write_print_return_wit_1
  unfold canonical_write_print_return_wit_1
  left
  intro before dst ch H1
  intro state hh
  have hslot:=slot_print before ch H1
  have hsp :
    (naive_C_Rules.CharArray.full dst 8 ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))
    |-- (naive_C_Rules.CharArray.full dst 8 ((replace_Znth 7 0 (replace_Znth 6 ch (replace_Znth 5 32 (replace_Znth 4 84 (replace_Znth 3 78 (replace_Znth 2 73 (replace_Znth 1 82 (replace_Znth 0 80 before)))))))))) := by
    cancel
  have hp0 : (((@Zlength Int) (((replace_Znth 7 0 (replace_Znth 6 ch (replace_Znth 5 32 (replace_Znth 4 84 (replace_Znth 3 78 (replace_Znth 2 73 (replace_Znth 1 82 (replace_Znth 0 80 before))))))))))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (ActionSlotBridge (PrintAction (ch)) before ((replace_Znth 7 0 (replace_Znth 6 ch (replace_Znth 5 32 (replace_Znth 4 84 (replace_Znth 3 78 (replace_Znth 2 73 (replace_Znth 1 82 (replace_Znth 0 80 before)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth 7 0 (replace_Znth 6 ch (replace_Znth 5 32 (replace_Znth 4 84 (replace_Znth 3 78 (replace_Znth 2 73 (replace_Znth 1 82 (replace_Znth 0 80 before)))))))),hp0,hp1,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_before)
|--
  EX rows : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= k) ” &&
  “ (k <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (3 * n)) ” &&
  “ ((((0 : Int) + (k - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (k))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (k)) (0 : Int) out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (cursor) (cursor))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (LeftFirstPlan (cursor) (text))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro cursor text out_before s n k out __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  have hspec:=left_first_spec k text (by omega) (by omega)
  have hbridge:SolverOutputBridge (3*n) (LeftWalkPlan k k) 0 out_before out_before:=by
    rw[left_walk_start];exact bridge_empty (3*n) out_before H9
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_before)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (out_before)) := by
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : (k <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((((0 : Int) + (k - 1)) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (k))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (k)) (0 : Int) out_before (out_before)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (out_before) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨out_before,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 < p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 < p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have hrow:=H18 t (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 (rows))
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t (rows) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_split out t n rows __default hrowslen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (1 < p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : (p <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength Int) ((Znth t (rows) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= (p - 1)) ” &&
  “ ((p - 1) <= k) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + ((p - 1) - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) ((p - 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) ((p - 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= (p - 1)) ” &&
  “ ((p - 1) <= k) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + ((p - 1) - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) ((p - 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) ((p - 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro state hh
  have hrowslen:Zlength rows=3*n:=H20.2.2.1
  have hslot:ActionSlotBridge LeftAction (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H2
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H21 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after LeftAction H20 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H1 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hbridge:SolverOutputBridge (3*n) (LeftWalkPlan k (p-1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[left_walk_step k p (by omega)];exact hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (1 <= (p - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((p - 1) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((((t + 1) + ((p - 1) - 1)) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((t + 1) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) ((p - 1)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) ((p - 1))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((1 <= n) -> ((t + ((2 * (n - 1)) + 1)) < (3 * n))) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before rows) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have hpos:p=1:=by omega
  have hbridge:SolverOutputBridge (3*n) (LeftWalkPlan k 1++ForwardSweepPlan text 1) t out_before rows:=by
    simpa only[hpos,H7,forward_start,List.append_nil] using H17
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (rows)) := by
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (1 <= (n + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((1 <= n) -> ((t + ((2 * (n - 1)) + 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have himp14:=H14 (by omega)
  have hrow:=H18 t (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 (rows))
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t (rows) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_split out t n rows __default hrowslen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (p <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : ((t + ((2 * (n - p)) + 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp20 : (((@Zlength Int) ((Znth t (rows) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (n - p))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (n - p))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) rows_2 __default))
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have hrowslen:Zlength rows=3*n:=H22.2.2.1
  have himp18:=H18 (by omega)
  have hslot:ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H3
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H23 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after (PrintAction ((Znth (p - 1) text (0 : Int)))) H22 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H2 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hret:=hnext.1
  have hnextrow:=hshape (t+1) (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 ((replace_Znth t after rows)))
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) ((replace_Znth t after rows)) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    sep_apply (row_split out (t+1) n (replace_Znth t after rows) __default hnewlen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (p < n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= ((t + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : (((t + 1) + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : (((t + 1) + (2 * (n - p))) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : ((t + 1) = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength Int) ((Znth (t + 1) ((replace_Znth t after rows)) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro state hh
  have hrowslen:Zlength rows=3*n:=H20.2.2.1
  have hslot:ActionSlotBridge RightAction (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H2
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H21 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after RightAction H20 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H1 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hcond:(p<Zlength text):=by omega
  have hbridge:SolverOutputBridge (3*n) (LeftWalkPlan k 1++ForwardSweepPlan text (p+1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[forward_step text p (by omega),if_pos hcond]
    simpa only[List.append_assoc,List.append_nil] using hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= (p + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : ((p + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have hrowslen:Zlength rows=3*n:=H22.2.2.1
  have hslot:ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H3
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H23 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after (PrintAction ((Znth (p - 1) text (0 : Int)))) H22 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H2 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hcond:¬(p<Zlength text):=by omega
  have hbridge:SolverOutputBridge (3*n) (LeftWalkPlan k 1++ForwardSweepPlan text (p+1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[forward_step text p (by omega),if_neg hcond]
    simpa only[List.append_assoc,List.append_nil] using hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) <= (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= (p + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : ((p + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_before)
|--
  EX rows : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= k) ” &&
  “ (k <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (3 * n)) ” &&
  “ ((((0 : Int) + (n - k)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (k))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (k)) (0 : Int) out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (cursor) (cursor))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (RightFirstPlan (cursor) (text))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  left
  intro cursor text out_before s n k out __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  have hspec:=right_first_spec k text (by omega) (by omega)
  have hbridge:SolverOutputBridge (3*n) (RightWalkPlan k k) 0 out_before out_before:=by
    rw[right_walk_start];exact bridge_empty (3*n) out_before H9
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_before)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (out_before)) := by
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (k <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((((0 : Int) + (n - k)) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (k))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (k)) (0 : Int) out_before (out_before)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (out_before) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨out_before,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have hrow:=H18 t (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 (rows))
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t (rows) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_split out t n rows __default hrowslen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (k <= p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : (p < n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength Int) ((Znth t (rows) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= (p + 1)) ” &&
  “ ((p + 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + (n - (p + 1))) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) ((p + 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) ((p + 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= (p + 1)) ” &&
  “ ((p + 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + (n - (p + 1))) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) ((p + 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) ((p + 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro state hh
  have hrowslen:Zlength rows=3*n:=H20.2.2.1
  have hslot:ActionSlotBridge RightAction (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H2
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H21 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after RightAction H20 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H1 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hbridge:SolverOutputBridge (3*n) (RightWalkPlan k (p+1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[right_walk_step k p (by omega)];exact hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (k <= (p + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((p + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((((t + 1) + (n - (p + 1))) + ((2 * n) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((t + 1) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) ((p + 1)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) ((p + 1))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((n > (0 : Int)) -> ((t + ((2 * n) - 1)) < (3 * n))) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before rows) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have hpos:p=n:=by omega
  have hbridge:SolverOutputBridge (3*n) (RightWalkPlan k n++BackwardSweepPlan text n) t out_before rows:=by
    simpa only[hpos,H7,backward_start,List.append_nil] using H17
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (rows)) := by
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (n <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((n > (0 : Int)) -> ((t + ((2 * n) - 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t rows_2 __default))
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hrowslen:Zlength rows=3*n:=H17.2.2.1
  have himp14:=H14 (by omega)
  have hrow:=H18 t (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 (rows))
  ** (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth t (rows) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_split out t n rows __default hrowslen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (p <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : (t < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : ((t + ((2 * p) - 1)) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i (rows) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp20 : (((@Zlength Int) ((Znth t (rows) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 < p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (p - 1))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 < p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (p - 1))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) rows_2 __default))
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have hrowslen:Zlength rows=3*n:=H22.2.2.1
  have himp18:=H18 (by omega)
  have hslot:ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H3
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H23 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after (PrintAction ((Znth (p - 1) text (0 : Int)))) H22 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H2 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hret:=hnext.1
  have hnextrow:=hshape (t+1) (by omega)
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 ((replace_Znth t after rows)))
  ** (naive_C_Rules.CharArray.full ((out + ((t + 1) * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 (Znth (t + 1) ((replace_Znth t after rows)) __default)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    sep_apply (row_split out (t+1) n (replace_Znth t after rows) __default hnewlen (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : (1 < p) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : (p <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= ((t + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : (((t + 1) + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : (((t + 1) + (2 * (p - 1))) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : ((t + 1) = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp17 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength Int) ((Znth (t + 1) ((replace_Znth t after rows)) __default))) = 8) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro state hh
  have hrowslen:Zlength rows=3*n:=H20.2.2.1
  have hslot:ActionSlotBridge LeftAction (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H2
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H21 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after LeftAction H20 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H1 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hcond:(1<p):=by omega
  have hbridge:SolverOutputBridge (3*n) (RightWalkPlan k n++BackwardSweepPlan text (p-1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[backward_step text p (by omega),if_pos hcond]
    simpa only[List.append_assoc,List.append_nil] using hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ((0 : Int) <= (p - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : ((p - 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (naive_C_Rules.CharArray2.full out (3 * n) 8 rows_2)
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  left
  intro cursor text out_before s n k out rows p t after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have hrowslen:Zlength rows=3*n:=H22.2.2.1
  have hslot:ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows []) after:=by
    rw[Znth_indep rows t [] __default (by omega)];exact H3
  have hshape0:∀i,0≤i ∧ i<3*n → Zlength (Znth i rows [])=8:=by
    intro i hi
    rw[Znth_indep rows i [] __default (by omega)];exact H23 i hi
  have hnext:=bridge_append (3*n) t _ out_before rows after (PrintAction ((Znth (p - 1) text (0 : Int)))) H22 hslot (by omega)
  have hshape1:=rows_replace_length rows (3*n) t after hrowslen (by omega) H2 hshape0
  have hnewlen:Zlength (replace_Znth t after rows)=3*n:=by rw[Zlength_replace_Znth,hrowslen]
  have hshape:∀i,0≤i ∧ i<3*n → Zlength (Znth i (replace_Znth t after rows) __default)=8:=by
    intro i hi
    rw[Znth_indep (replace_Znth t after rows) i __default [] (by omega)];exact hshape1 i hi
  have hcond:¬(1<p):=by omega
  have hbridge:SolverOutputBridge (3*n) (RightWalkPlan k n++BackwardSweepPlan text (p-1)) (t+1) out_before (replace_Znth t after rows):=by
    rw[backward_step text p (by omega),if_neg hcond]
    simpa only[List.append_assoc,List.append_nil] using hnext
  have hret:=hbridge.1
  have hsp :
    (naive_C_Rules.CharArray.full ((out + (t * (8 : Int))) + ((0 : Int) * (1 : Int))) 8 after)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 ((replace_Znth t after rows))) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (row_merge out t n rows after (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (k <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp3 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp5 : (n = ((@Zlength Int) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp6 : (k = cursor) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp7 : ((k - 1) > (n - k)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp8 : ((0 : Int) <= (p - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp9 : ((p - 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp10 : ((0 : Int) <= (t + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp11 : ((t + 1) < (3 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp12 : (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp13 : ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp14 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp15 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before ((replace_Znth t after rows))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i ((replace_Znth t after rows)) __default))) = 8)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(replace_Znth t after rows),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX out_spec : (List (Int × Int)), EX out_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * n) out_spec t out_before out_after) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_after)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  EX out_spec : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * ((@Zlength Int) (text))) out_spec ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))) out_before rows) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hpos:p=n+1:=by omega
  have hbridge:SolverOutputBridge (3*n) (LeftFirstPlan k text) t out_before rows:=by
    simpa only[LeftFirstPlan,hpos,H7] using H17
  have hspec:SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec cursor text (LeftFirstPlan k text):=by
    simpa only[H8] using H16
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (rows)) := by
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text ((LeftFirstPlan k text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (SolverOutputBridge (3 * n) ((LeftFirstPlan k text)) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(LeftFirstPlan k text),rows,hp0,hp1,hsp state hh⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
|--
  EX out_spec : (List (Int × Int)), EX out_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * n) out_spec t out_before out_after) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 out_after)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  EX out_spec : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * ((@Zlength Int) (text))) out_spec ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))) out_before rows) ”
  &&  emp
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  left
  intro cursor text out_before s n k out rows p t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hpos:p=0:=by omega
  have hbridge:SolverOutputBridge (3*n) (RightFirstPlan k text) t out_before rows:=by
    simpa only[RightFirstPlan,hpos,H7] using H17
  have hspec:SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec cursor text (RightFirstPlan k text):=by
    simpa only[H8] using H16
  have hsp :
    (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 rows)
    |-- (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.CharArray2.full out (3 * n) 8 (rows)) := by
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text ((RightFirstPlan k text))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  have hp1 : (SolverOutputBridge (3 * n) ((RightFirstPlan k text)) t out_before (rows)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_replace_Znth,left_walk_start,right_walk_start,Zlength_nil] <;> first | assumption | rfl | omega)
  exact ⟨(RightFirstPlan k text),rows,hp0,hp1,hsp state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_proof_manual
