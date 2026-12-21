import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



open SimpleC.EE.LLM_bench.Codeforces.Array2
open SimpleC.SL.Array2LibCore.Array2LibCoreSig

private theorem single_mixed_out (m c:Int) (row:List (Option Int)) :
    naive_C_Rules.IntArray2.mixed_full m 1 c [row] |-- naive_C_Rules.IntArray.mixed_full m c row := by
  change (naive_C_Rules.IntArray.mixed_full (m+0*c*4) c row **
    (“ (0+1: Int)=1 ” && emp)) |-- _
  simp only[Int.zero_mul,Int.add_zero]
  Intros_p he
  cancel

private theorem single_full_in (m c:Int) (row:List Int) :
    naive_C_Rules.IntArray.full m c row |-- naive_C_Rules.IntArray2.full m 1 c [row] := by
  change _ |-- (naive_C_Rules.IntArray.full (m+0*c*4) c row **
    (“ (0+1: Int)=1 ” && emp))
  simp only[Int.zero_mul,Int.add_zero]
  split_pure_spatial
  · cancel
  · dump_pre_spatial
    rfl

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (c ≠ 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (ConstructionPrefix r c rows_2 (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (c ≠ 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (ConstructionPrefix r c rows_2 (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro r c m rows __default H1 H2 H3 H4 H5 H6 H7 H8
  subst r
  have he:rows=[StagedConstructionRow 1 c 0 0] := H2
  rw[he]
  sep_apply (single_mixed_out m c (StagedConstructionRow 1 c 0 0))
  Exists [StagedConstructionRow 1 c 0 0]
  simp only[Znth0_cons]
  have hp:ConstructionPrefix 1 c [StagedConstructionRow 1 c 0 0] 0 := rfl
  entailer!

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (2 <= c)) (PreH3 : (c <= 500)) (PreH4 : (ConstructionPrefix r c rows (0 : Int))) ,
  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((0 : Int) <= (1 - 1)) ” &&
  “ ((1 - 1) <= c) ” &&
  “ (ConstructionPrefix r c rows_2 (1 - 1)) ”
  &&  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows_2 __default))

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  intro r c m rows __default H1 H2 H3 H4
  Exists rows
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (naive_C_Rules.IntArray.mixed_full m c ((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))))
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= ((j + 1) - 1)) ” &&
  “ (((j + 1) - 1) <= c) ” &&
  “ (ConstructionPrefix r c rows_2 ((j + 1) - 1)) ”
  &&  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  TT && emp 
|--
  EX rows_2 : (List (List (Option Int))),
  “ (((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))) = (Znth (0 : Int) rows_2 __default)) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= ((j + 1) - 1)) ” &&
  “ (((j + 1) - 1) <= c) ” &&
  “ (ConstructionPrefix 1 c rows_2 ((j + 1) - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro r c rows j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  subst r
  have hp:=single_row_step c j rows __default ⟨H5,H1⟩ H9
  rw[show j+1-1=j by omega]
  exact ⟨[replace_Znth (j-1) (some (j+1)) (Znth 0 rows __default)],rfl,(by change 1≤j+1;omega),(by change j+1≤c+1;omega),(by change 0≤j;omega),H1,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (r + 1)) ” &&
  “ ((0 : Int) <= ((1 - 1) * c)) ” &&
  “ (((1 - 1) * c) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (ConstructionPrefix r c rows_2 ((1 - 1) * c)) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows ((1 - 1) * c)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro r c rows H1 H2 H3 H4 H5 H6 H7 state hh
  simpa only[Int.sub_self,Int.zero_mul] using (show ConstructionPrefix r c rows 0 ∧ naive_C_Rules.emp state from ⟨H2,hh.2⟩)

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + (1 - 1))) ” &&
  “ ((((i - 1) * c) + (1 - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * 1)) ” &&
  “ ((1 <= c) -> (((c + i) * 1) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + (1 - 1))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i - 1) * c) + (1 - 1))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro r c rows i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  exact ⟨by simpa only[Int.sub_self,Int.add_zero] using H11,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (r + 1)) ” &&
  “ ((0 : Int) <= (((i + 1) - 1) * c)) ” &&
  “ ((((i + 1) - 1) * c) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (ConstructionPrefix r c rows_2 (((i + 1) - 1) * c)) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i + 1) - 1) * c)) ” &&
  “ ((((i + 1) - 1) * c) <= (r * c)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro r c rows i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have he:(i+1-1)*c=(i-1)*c+(j-1) := by
    have hj:j=c+1 := by omega
    rw[hj];ring
  rw[he]
  exact ⟨H15,H11,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (naive_C_Rules.IntArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (naive_C_Rules.IntArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + ((j + 1) - 1))) ” &&
  “ ((((i - 1) * c) + ((j + 1) - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * (j + 1))) ” &&
  “ (((j + 1) <= c) -> (((c + i) * (j + 1)) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + ((j + 1) - 1))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (((c + i) * j) <= INT_MAX)) (PreH2 : (((c + i) * j) >= INT_MIN)) (PreH3 : (j <= c)) (PreH4 : (2 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) (PreH8 : (1 <= i)) (PreH9 : (i <= r)) (PreH10 : (1 <= j)) (PreH11 : (j <= (c + 1))) (PreH12 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH13 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH14 : ((r * c) <= 250000)) (PreH15 : (1 <= ((c + i) * j))) (PreH16 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH17 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (naive_C_Rules.IntArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (naive_C_Rules.IntArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + ((j + 1) - 1))) ” &&
  “ ((((i - 1) * c) + ((j + 1) - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * (j + 1))) ” &&
  “ (((j + 1) <= c) -> (((c + i) * (j + 1)) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + ((j + 1) - 1))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows_2)
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro r c m rows i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hp:=multirow_step r c i j rows __default H4 H6 ⟨H8,H9⟩ ⟨H10,H3⟩ H17
  have hfront:0≤(i-1)*c+j ∧ (i-1)*c+j≤r*c := by constructor <;> nlinarith [mul_nonneg (show 0≤i-1 by omega) (show 0≤c by omega),mul_nonneg (show 0≤r-i by omega) (show 0≤c by omega)]
  have hpos:1≤(c+i)*(j+1) := by nlinarith [mul_nonneg (show 0≤c+i-1 by omega) (show 0≤j by omega)]
  have hupper:j+1≤c→(c+i)*(j+1)≤500000 := by
    intro h
    nlinarith [mul_nonneg (show 0≤1000-(c+i) by omega) (show 0≤j+1 by omega),mul_nonneg (show 0≤500-(j+1) by omega) (show (0:Int)≤1000 by omega)]
  have ha:m+((i-1)*c+(j-1))*sizeof(INT)=m+(i-1)*c*sizeof(INT)+(j-1)*sizeof(INT) := by ring
  rw[ha]
  have hmerge:=naive_C_Rules.IntArray.mixed_missing_i_merge_to_mixed_full (m+(i-1)*c*sizeof(INT)) (j-1) c (some ((c+i)*j)) (Znth (i-1) rows __default) ⟨by omega,by omega⟩
  change (((m+(i-1)*c*sizeof(INT)+(j-1)*sizeof(INT)) # Int |-> ((c+i)*j)) ** naive_C_Rules.IntArray.mixed_missing_i (m+(i-1)*c*sizeof(INT)) (j-1) 0 c (Znth (i-1) rows __default)) |-- naive_C_Rules.IntArray.mixed_full (m+(i-1)*c*sizeof(INT)) c (replace_Znth (j-1) (some ((c+i)*j)) (Znth (i-1) rows __default)) at hmerge
  sep_apply hmerge
  have hmerge2:=naive_C_Rules.IntArray2.mixed_missing_i_merge_to_mixed_full m (i-1) r c rows (replace_Znth (j-1) (some ((c+i)*j)) (Znth (i-1) rows __default)) ⟨by omega,by omega⟩
  change (naive_C_Rules.IntArray.mixed_full (m+(i-1)*c*sizeof(INT)) c (replace_Znth (j-1) (some ((c+i)*j)) (Znth (i-1) rows __default)) ** naive_C_Rules.IntArray2.mixed_missing_i m (i-1) 0 r c rows) |-- _ at hmerge2
  sep_apply hmerge2
  Exists (replace_Znth (i-1) (replace_Znth (j-1) (some ((c+i)*j)) (Znth (i-1) rows __default)) rows)
  rw[show j+1-1=j by omega]
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  (naive_C_Rules.IntArray2.mixed_full m r c rows)
|--
  EX out_spec : (Option (List (List Int))), EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec) ” &&
  “ (out_spec = ((@Option.some (List (List Int))) (matrix))) ” &&
  “ (1 = 1) ”
  &&  (naive_C_Rules.IntArray2.full m r c matrix)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  TT && emp 
|--
  EX matrix : (List (List Int)),
  “ (rows = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  (matrix))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c ((@Option.some (List (List Int))) (matrix))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro r c rows i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have he:(i-1)*c=r*c := by
    have hi:i=r+1 := by omega
    rw[hi];ring
  rw[he] at H11
  have hp:=prefix_complete r c rows (by omega) H4 H11
  exact ⟨ConstructionMatrix r c,hp,matrix_spec r c ⟨by omega,H3⟩ ⟨H4,H5⟩ (Or.inl (by omega)),hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX out_spec : (Option (List (List Int))), EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec) ” &&
  “ (out_spec = ((@Option.some (List (List Int))) (matrix))) ” &&
  “ (1 = 1) ”
  &&  (naive_C_Rules.IntArray2.full m r c matrix)
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (naive_C_Rules.IntArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c ((@Option.some (List (List Int))) (matrix))) ”
  &&  (naive_C_Rules.IntArray2.full m r c matrix)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro r c m rows j __default H1 H2 H3 H4 H5 H6 H7 H8 H9
  subst r
  have he:j-1=1*c := by omega
  rw[he] at H9
  have hp:=prefix_complete 1 c rows (by omega) (by omega) H9
  let row:=(ConstructionIndices c).map (fun j=>ConstructionCell 1 c 0 j)
  have hm:ConstructionMatrix 1 c=[row] := rfl
  have hs:rows=[row.map some] := hp
  have hspec:=matrix_spec 1 c ⟨by omega,by omega⟩ ⟨by omega,H4⟩ (Or.inr (by omega))
  rw[hm] at hspec
  rw[hs,Znth0_cons]
  sep_apply (naive_C_Rules.IntArray.mixed_full_to_full m c row)
  sep_apply (single_full_in m c row)
  Exists [row]
  entailer!

private noncomputable def canonical_solver_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  (naive_C_Rules.IntArray2.undef_full m r c)
|--
  EX out_spec_2 : (Option (List (List Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec_2) ” &&
  “ (out_spec_2 = (@Option.none (List (List Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.undef_full m r c)
) ∨
(
forall (r : Int) (c : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  1 1 (@Option.none (List (List Int)))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_return_wit_3 := by
  change canonical_solver_return_wit_3
  unfold canonical_solver_return_wit_3
  right
  intro r c H1 H2 H3 H4 H5 H6 state hh
  exact ⟨one_by_one_spec,hh.2⟩

private noncomputable def canonical_solver_which_implies_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (r : Int) (c : Int) (m : Int) ,
  (naive_C_Rules.IntArray2.undef_full m r c)
|--
  EX rows : (List (List (Option Int))),
  “ (ConstructionPrefix r c rows (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows)
) ∨
(
forall (r : Int) (c : Int) (m : Int) ,
  (naive_C_Rules.IntArray2.undef_full m r c)
|--
  EX rows : (List (List (Option Int))),
  “ (ConstructionPrefix r c rows (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.mixed_full m r c rows)
)

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_which_implies_wit_1 := by
  change canonical_solver_which_implies_wit_1
  unfold canonical_solver_which_implies_wit_1
  right
  intro r c m
  intro state hh
  refine ⟨StagedConstruction r c 0,rfl,?_⟩
  rw[staged_zero]
  exact naive_C_Rules.IntArray2.undef_full_to_mixed_full m r c state hh

theorem proof_of_solver_safety_wit_28 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal.solver_safety_wit_28 := by
  intro r c m rows i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hlo : 0 ≤ (c + i) * j := mul_nonneg (by omega) (by omega)
  have hhi : (c + i) * j ≤ 1000 * 500 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_proof_manual
