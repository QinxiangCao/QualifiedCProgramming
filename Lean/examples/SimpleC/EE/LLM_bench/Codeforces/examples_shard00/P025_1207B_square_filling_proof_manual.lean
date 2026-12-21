import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



open SimpleC.EE.LLM_bench.Codeforces.Array2

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 50)) (PreH3 : (2 <= m)) (PreH4 : (m <= 50)) (PreH5 : (((@Zlength (List Int)) (matrix)) = n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i matrix __default))) = m))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < m)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH8 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) ,
  (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops ((@List.nil (Int × Int)))))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 ((@repeat_Z Int) ((0 : Int)) (2500)))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
|--
  EX result : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) (result))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * (m - 1))) ” &&
  “ ((0 : Int) <= 2500) ” &&
  “ (ScanOperations n m matrix (0 : Int) (0 : Int) result) ” &&
  “ (((@Zlength Int) ((made_state (result)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 50)) (PreH3 : (2 <= m)) (PreH4 : (m <= 50)) (PreH5 : (((@Zlength (List Int)) (matrix)) = n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i matrix __default))) = m))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < m)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH8 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) ,
  TT && emp 
|--
  EX result : (List (Int × Int)),
  “ ((staged_ops ((@List.nil (Int × Int)))) = (staged_ops (result))) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) (2500)) = (made_state (result))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((@Zlength (List Int)) (matrix)) - 1)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) (result))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * (m - 1))) ” &&
  “ ((0 : Int) <= 2500) ” &&
  “ (ScanOperations ((@Zlength (List Int)) (matrix)) m matrix (0 : Int) (0 : Int) result) ” &&
  “ (((@Zlength Int) ((made_state (result)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_1  := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_1
  right
  intro matrix matrix_mem n m default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨staged_length [], made_length [], scan_initial n m matrix, rfl, made_nil.symm, hh.2⟩

/- Provided by the generated auto proof.
private noncomputable def canonical_solver_entail_wit_2 : Prop :=
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= (i * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix i (0 : Int) result)) (PreH19 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH20 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (0 : Int))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (0 : Int) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  intro matrix matrix_mem n m a ops result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  exact ⟨result,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,(by change i<n-1; omega),(by change (0:Int)≤0; omega),(by change 0≤m-1; omega),H14,H15,(by change count≤i*(m-1)+0; omega),H17,H18,H19,H20,hh⟩
-/

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + 1) >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < (n - 1))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (m - 1))) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * (m - 1)) + j))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix i j result)) (PreH21 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH22 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i + 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (i + 1) (0 : Int) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + 1) >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < (n - 1))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (m - 1))) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * (m - 1)) + j))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix i j result)) (PreH21 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH22 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  TT && emp 
|--
  “ (ScanOperations n m matrix (i + 1) (0 : Int) result) ” &&
  “ (count <= ((i + 1) * (m - 1))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro matrix matrix_mem n m result i j count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hj:j=m-1 := by omega
  rw[hj] at H20
  have ht:=scan_next_row n m matrix i result H20
  exact ⟨ht, (by change count≤(i+1)*(m-1); nlinarith), hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : ((0 : Int) <= ((i * 50) + j))) (PreH2 : (((i * 50) + j) < 2500)) (PreH3 : ((0 : Int) <= (((i + 1) * 50) + j))) (PreH4 : ((((i + 1) * 50) + j) < 2500)) (PreH5 : ((0 : Int) <= ((i * 50) + (j + 1)))) (PreH6 : (((i * 50) + (j + 1)) < 2500)) (PreH7 : ((0 : Int) <= (((i + 1) * 50) + (j + 1)))) (PreH8 : ((((i + 1) * 50) + (j + 1)) < 2500)) (PreH9 : ((count + 1) <= INT_MAX)) (PreH10 : ((count + 1) >= INT_MIN)) (PreH11 : ((0 : Int) <= (2 * count))) (PreH12 : (((2 * count) + 1) < 5000)) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (m >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH22 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH23 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH24 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH25 : ((j + 1) < m)) (PreH26 : (2 <= n)) (PreH27 : (n <= 50)) (PreH28 : (2 <= m)) (PreH29 : (m <= 50)) (PreH30 : (((@Zlength (List Int)) (matrix)) = n)) (PreH31 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH32 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH33 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH34 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH35 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < (n - 1))) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (m - 1))) (PreH40 : (count = ((@Zlength (Int × Int)) (result)))) (PreH41 : ((0 : Int) <= count)) (PreH42 : (count <= ((i * (m - 1)) + j))) (PreH43 : (count <= 2500)) (PreH44 : (ScanOperations n m matrix i j result)) (PreH45 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH46 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 ((@replace_Znth Int) ((((i + 1) * 50) + (j + 1))) (1) (((@replace_Znth Int) (((i * 50) + (j + 1))) (1) (((@replace_Znth Int) ((((i + 1) * 50) + j)) (1) (((@replace_Znth Int) (((i * 50) + j)) (1) ((made_state (result)))))))))))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 ((@replace_Znth (Option Int)) (((2 * count) + 1)) (((@Option.some Int) ((j + 1)))) (((@replace_Znth (Option Int)) ((2 * count)) (((@Option.some Int) ((i + 1)))) ((staged_ops (result)))))))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1)))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ ((count + 1) = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= ((i * (m - 1)) + (j + 1))) ” &&
  “ ((count + 1) <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : ((0 : Int) <= ((i * 50) + j))) (PreH2 : (((i * 50) + j) < 2500)) (PreH3 : ((0 : Int) <= (((i + 1) * 50) + j))) (PreH4 : ((((i + 1) * 50) + j) < 2500)) (PreH5 : ((0 : Int) <= ((i * 50) + (j + 1)))) (PreH6 : (((i * 50) + (j + 1)) < 2500)) (PreH7 : ((0 : Int) <= (((i + 1) * 50) + (j + 1)))) (PreH8 : ((((i + 1) * 50) + (j + 1)) < 2500)) (PreH9 : ((count + 1) <= INT_MAX)) (PreH10 : ((count + 1) >= INT_MIN)) (PreH11 : ((0 : Int) <= (2 * count))) (PreH12 : (((2 * count) + 1) < 5000)) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (m >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH22 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH23 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH24 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH25 : ((j + 1) < m)) (PreH26 : (2 <= n)) (PreH27 : (n <= 50)) (PreH28 : (2 <= m)) (PreH29 : (m <= 50)) (PreH30 : (((@Zlength (List Int)) (matrix)) = n)) (PreH31 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH32 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH33 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH34 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH35 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < (n - 1))) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (m - 1))) (PreH40 : (count = ((@Zlength (Int × Int)) (result)))) (PreH41 : ((0 : Int) <= count)) (PreH42 : (count <= ((i * (m - 1)) + j))) (PreH43 : (count <= 2500)) (PreH44 : (ScanOperations n m matrix i j result)) (PreH45 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH46 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1)))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))))
|--
  EX result_2 : (List (Int × Int)),
  “ (((@replace_Znth (Option Int)) (((2 * count) + 1)) (((@Option.some Int) ((j + 1)))) (((@replace_Znth (Option Int)) ((2 * count)) (((@Option.some Int) ((i + 1)))) ((staged_ops (result)))))) = (staged_ops (result_2))) ” &&
  “ (((@replace_Znth Int) ((((i + 1) * 50) + (j + 1))) (1) (((@replace_Znth Int) (((i * 50) + (j + 1))) (1) (((@replace_Znth Int) ((((i + 1) * 50) + j)) (1) (((@replace_Znth Int) (((i * 50) + j)) (1) ((made_state (result)))))))))) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ ((count + 1) = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= ((i * (m - 1)) + (j + 1))) ” &&
  “ ((count + 1) <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H35 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H35 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H35 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H35 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H21 H22 H23 H24 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H21 H22 H23 H24
  have hb00:=H32 i j (by omega)
  change Cell matrix i j=0 ∨ Cell matrix i j=1 at hb00
  have hb10:=H32 (i+1) j (by omega)
  change Cell matrix (i+1) j=0 ∨ Cell matrix (i+1) j=1 at hb10
  have hb01:=H32 i (j+1) (by omega)
  change Cell matrix i (j+1)=0 ∨ Cell matrix i (j+1)=1 at hb01
  have hb11:=H32 (i+1) (j+1) (by omega)
  change Cell matrix (i+1) (j+1)=0 ∨ Cell matrix (i+1) (j+1)=1 at hb11
  have hg:GoodBlock n m matrix (i,j) := ⟨by unfold LegalOperation;dsimp only;omega,by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩
  have ht:=scan_step_add n m matrix i j result H44 hg
  have hcap:=scan_capacity n m i j count ⟨H26,H27⟩ ⟨H28,H29⟩ (by omega) (by omega) ⟨H41,H42⟩
  have hs:=staged_add result (i,j) (by omega)
  have hmade:=made_add result i j (by omega) (by omega)
  have hlen:Zlength (result++[(i,j)])=Zlength result+1 := by rw[Zlength_app];rfl
  refine ⟨result++[(i,j)],?_,hmade.symm,H26,H27,H28,H29,H30,H31,H32,H33,H34,H35,H36,H37,?_,?_,?_,?_,?_,?_,ht,made_length _,staged_length _,hh⟩
  · rw[H40]
    exact hs.symm
  · change 0≤j+1;omega
  · change j+1≤m-1;omega
  · change count+1=Zlength (result++[(i,j)]);omega
  · change 0≤count+1;omega
  · change count+1≤i*(m-1)+(j+1);omega
  · change count+1≤2500;omega

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH4 : ((j + 1) < m)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : (2 <= m)) (PreH8 : (m <= 50)) (PreH9 : (((@Zlength (List Int)) (matrix)) = n)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH11 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH12 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (m - 1))) (PreH19 : (count = ((@Zlength (Int × Int)) (result)))) (PreH20 : ((0 : Int) <= count)) (PreH21 : (count <= ((i * (m - 1)) + j))) (PreH22 : (count <= 2500)) (PreH23 : (ScanOperations n m matrix i j result)) (PreH24 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH25 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH4 : ((j + 1) < m)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : (2 <= m)) (PreH8 : (m <= 50)) (PreH9 : (((@Zlength (List Int)) (matrix)) = n)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH11 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH12 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (m - 1))) (PreH19 : (count = ((@Zlength (Int × Int)) (result)))) (PreH20 : ((0 : Int) <= count)) (PreH21 : (count <= ((i * (m - 1)) + j))) (PreH22 : (count <= 2500)) (PreH23 : (ScanOperations n m matrix i j result)) (PreH24 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH25 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))
|--
  EX result_2 : (List (Int × Int)),
  “ ((staged_ops (result)) = (staged_ops (result_2))) ” &&
  “ ((made_state (result)) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H14 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H14 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H14 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H14 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H1 H2 H3 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H1 H2 H3
  have hbad:¬GoodBlock n m matrix (i,j) := by
    intro hg
    have hcell:=hg.2.2.2.1
    dsimp only at hcell
    omega
  have ht:=scan_step_keep n m matrix i j result H23 hbad
  refine ⟨result,rfl,rfl,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,?_,?_,H19,H20,?_,H22,ht,made_length _,staged_length _,hh⟩
  · change 0≤j+1;omega
  · change j+1≤m-1;omega
  · change count≤i*(m-1)+(j+1);omega

private noncomputable def canonical_solver_entail_wit_6_3 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) = (0 : Int))) (PreH2 : ((j + 1) < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (m - 1))) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * (m - 1)) + j))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix i j result)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) = (0 : Int))) (PreH2 : ((j + 1) < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (m - 1))) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * (m - 1)) + j))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix i j result)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
|--
  EX result_2 : (List (Int × Int)),
  “ ((staged_ops (result)) = (staged_ops (result_2))) ” &&
  “ ((made_state (result)) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_6_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_3 := by
  change canonical_solver_entail_wit_6_3
  unfold canonical_solver_entail_wit_6_3
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H12 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H12 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H12 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H12 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H1 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H1
  have hbad:¬GoodBlock n m matrix (i,j) := by
    intro hg
    have hcell:=hg.2.1
    dsimp only at hcell
    omega
  have ht:=scan_step_keep n m matrix i j result H21 hbad
  refine ⟨result,rfl,rfl,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,?_,?_,H17,H18,?_,H20,ht,made_length _,staged_length _,hh⟩
  · change 0≤j+1;omega
  · change j+1≤m-1;omega
  · change count≤i*(m-1)+(j+1);omega

private noncomputable def canonical_solver_entail_wit_6_4 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH3 : ((j + 1) < m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : (2 <= m)) (PreH7 : (m <= 50)) (PreH8 : (((@Zlength (List Int)) (matrix)) = n)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH10 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH11 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (m - 1))) (PreH18 : (count = ((@Zlength (Int × Int)) (result)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * (m - 1)) + j))) (PreH21 : (count <= 2500)) (PreH22 : (ScanOperations n m matrix i j result)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH3 : ((j + 1) < m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : (2 <= m)) (PreH7 : (m <= 50)) (PreH8 : (((@Zlength (List Int)) (matrix)) = n)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH10 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH11 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (m - 1))) (PreH18 : (count = ((@Zlength (Int × Int)) (result)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * (m - 1)) + j))) (PreH21 : (count <= 2500)) (PreH22 : (ScanOperations n m matrix i j result)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))
|--
  EX result_2 : (List (Int × Int)),
  “ ((staged_ops (result)) = (staged_ops (result_2))) ” &&
  “ ((made_state (result)) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_6_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_4 := by
  change canonical_solver_entail_wit_6_4
  unfold canonical_solver_entail_wit_6_4
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H13 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H13 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H13 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H13 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H1 H2 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H1 H2
  have hbad:¬GoodBlock n m matrix (i,j) := by
    intro hg
    have hcell:=hg.2.2.1
    dsimp only at hcell
    omega
  have ht:=scan_step_keep n m matrix i j result H22 hbad
  refine ⟨result,rfl,rfl,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,?_,?_,H18,H19,?_,H21,ht,made_length _,staged_length _,hh⟩
  · change 0≤j+1;omega
  · change j+1≤m-1;omega
  · change count≤i*(m-1)+(j+1);omega

private noncomputable def canonical_solver_entail_wit_6_5 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1))) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH5 : ((j + 1) < m)) (PreH6 : (2 <= n)) (PreH7 : (n <= 50)) (PreH8 : (2 <= m)) (PreH9 : (m <= 50)) (PreH10 : (((@Zlength (List Int)) (matrix)) = n)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH12 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH13 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH15 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < (n - 1))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (m - 1))) (PreH20 : (count = ((@Zlength (Int × Int)) (result)))) (PreH21 : ((0 : Int) <= count)) (PreH22 : (count <= ((i * (m - 1)) + j))) (PreH23 : (count <= 2500)) (PreH24 : (ScanOperations n m matrix i j result)) (PreH25 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH26 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1)))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1))) = (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH5 : ((j + 1) < m)) (PreH6 : (2 <= n)) (PreH7 : (n <= 50)) (PreH8 : (2 <= m)) (PreH9 : (m <= 50)) (PreH10 : (((@Zlength (List Int)) (matrix)) = n)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH12 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH13 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH15 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < (n - 1))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (m - 1))) (PreH20 : (count = ((@Zlength (Int × Int)) (result)))) (PreH21 : ((0 : Int) <= count)) (PreH22 : (count <= ((i * (m - 1)) + j))) (PreH23 : (count <= 2500)) (PreH24 : (ScanOperations n m matrix i j result)) (PreH25 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH26 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)) ((j + 1)))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))))
|--
  EX result_2 : (List (Int × Int)),
  “ ((staged_ops (result)) = (staged_ops (result_2))) ” &&
  “ ((made_state (result)) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (m - 1)) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * (m - 1)) + (j + 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix i (j + 1) result_2) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_6_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_5 := by
  change canonical_solver_entail_wit_6_5
  unfold canonical_solver_entail_wit_6_5
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H15 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H15 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H15 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H15 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H1 H2 H3 H4 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H1 H2 H3 H4
  have hbad:¬GoodBlock n m matrix (i,j) := by
    intro hg
    have hcell:=hg.2.2.2.2
    dsimp only at hcell
    omega
  have ht:=scan_step_keep n m matrix i j result H24 hbad
  refine ⟨result,rfl,rfl,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,H17,?_,?_,H20,H21,?_,H23,ht,made_length _,staged_length _,hh⟩
  · change 0≤j+1;omega
  · change j+1≤m-1;omega
  · change count≤i*(m-1)+(j+1);omega

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= (i * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix i (0 : Int) result)) (PreH19 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH20 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((n - 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result_2) ” &&
  “ (CheckedPrefix n m matrix result_2 (0 : Int) (0 : Int)) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= (i * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix i (0 : Int) result)) (PreH19 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH20 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  TT && emp 
|--
  “ (CheckedPrefix n m matrix result (0 : Int) (0 : Int)) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result) ” &&
  “ (count <= ((n - 1) * (m - 1))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro matrix matrix_mem n m result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hi:i=n-1 := by omega
  rw[hi] at H18 H16
  exact ⟨checked_initial _ _ _ _, H18, (by change count≤(n-1)*(m-1); omega), hh.2⟩

/- Provided by the generated auto proof.
private noncomputable def canonical_solver_entail_wit_8 : Prop :=
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= ((n - 1) * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH19 : (CheckedPrefix n m matrix result i (0 : Int))) (PreH20 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH21 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((n - 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result_2) ” &&
  “ (CheckedPrefix n m matrix result_2 i (0 : Int)) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  intro matrix matrix_mem n m a ops result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  exact ⟨result,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H1,(by change (0:Int)≤0; omega),(by change 0≤m; omega),H14,H15,H16,H17,H18,H19,H20,H21,hh⟩
-/

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((n - 1) * (m - 1)))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH21 : (CheckedPrefix n m matrix result i j)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((n - 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result_2) ” &&
  “ (CheckedPrefix n m matrix result_2 (i + 1) (0 : Int)) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((n - 1) * (m - 1)))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH21 : (CheckedPrefix n m matrix result i j)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  TT && emp 
|--
  “ (CheckedPrefix n m matrix result (i + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro matrix matrix_mem n m result i j count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hj:j=m := by omega
  rw[hj] at H21
  have ht:=checked_next_row n m matrix result i H21
  exact ⟨ht, hh.2⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) = (Znth ((i * 50) + j) (made_state (result)) (0 : Int)))) (PreH2 : (j < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= m)) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((n - 1) * (m - 1)))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH22 : (CheckedPrefix n m matrix result i j)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX result_2 : (List (Int × Int)),
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((n - 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result_2) ” &&
  “ (CheckedPrefix n m matrix result_2 i (j + 1)) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result_2)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result_2)))
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) = (Znth ((i * 50) + j) (made_state (result)) (0 : Int)))) (PreH2 : (j < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= m)) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((n - 1) * (m - 1)))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH22 : (CheckedPrefix n m matrix result i j)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
|--
  EX result_2 : (List (Int × Int)),
  “ ((staged_ops (result)) = (staged_ops (result_2))) ” &&
  “ ((made_state (result)) = (made_state (result_2))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (2 <= m) ” &&
  “ (m <= 50) ” &&
  “ (((@Zlength (List Int)) (matrix)) = n) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m)) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1))) ” &&
  “ (((@Zlength (List (Option Int))) (matrix_mem)) = 50) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int)))))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((n - 1) * (m - 1))) ” &&
  “ (count <= 2500) ” &&
  “ (ScanOperations n m matrix (n - 1) (0 : Int) result_2) ” &&
  “ (CheckedPrefix n m matrix result_2 i (j + 1)) ” &&
  “ (((@Zlength Int) ((made_state (result_2)))) = 2500) ” &&
  “ (((@Zlength (Option Int)) ((staged_ops (result_2)))) = 5000) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H12 i (by omega) j (by omega))
  simp only[h00.2] at hh H1 ⊢
  simp only[h00.1] at H1
  rw[made_cell result i j (by omega) (by omega)] at H1
  have ht:=checked_step n m matrix result i j H22 H1
  exact ⟨result,rfl,rfl,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,(by change 0≤j+1;omega),(by change j+1≤m;omega),H17,H18,H19,H20,H21,ht,H23,H24,hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (__default_3 : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= ((n - 1) * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH19 : (CheckedPrefix n m matrix result i (0 : Int))) (PreH20 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH21 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  EX ops_mem : (List (Option Int)), EX result_2 : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib.Spec  n m matrix ((@Option.some (List (Int × Int))) (result_2))) ” &&
  “ (count = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < count)) -> (((Znth (2 * i_2) ops_mem __default_2) = ((@Option.some Int) ((((@Prod.fst Int Int) ((Znth i_2 result_2 __default_3))) + 1)))) ∧ ((Znth ((2 * i_2) + 1) ops_mem __default_2) = ((@Option.some Int) ((((@Prod.snd Int Int) ((Znth i_2 result_2 __default_3))) + 1)))))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 ops_mem)
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (result : (List (Int × Int))) (i : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (__default_3 : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (count = ((@Zlength (Int × Int)) (result)))) (PreH15 : ((0 : Int) <= count)) (PreH16 : (count <= ((n - 1) * (m - 1)))) (PreH17 : (count <= 2500)) (PreH18 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH19 : (CheckedPrefix n m matrix result i (0 : Int))) (PreH20 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH21 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength (Int × Int)) (result)))) -> (((Znth (2 * i_2) (staged_ops (result)) __default_2) = ((@Option.some Int) ((((@Prod.fst Int Int) ((Znth i_2 result __default_3))) + 1)))) ∧ ((Znth ((2 * i_2) + 1) (staged_ops (result)) __default_2) = ((@Option.some Int) ((((@Prod.snd Int Int) ((Znth i_2 result __default_3))) + 1)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib.Spec  n m matrix ((@Option.some (List (Int × Int))) (result))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro matrix matrix_mem n m result i count __default __default_2 __default_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hi:i=n := by omega
  rw[hi] at H19
  have ht:=checked_complete n m matrix result H18 H19
  refine ⟨?_,ht,hh.2⟩
  intro k hk
  have hlen:Zlength result≤2500 := by omega
  have hs:=staged_pair result k hk hlen
  rw[Znth_indep (staged_ops result) (2*k) __default_2 none (by rw[staged_length];omega),Znth_indep (staged_ops result) (2*k+1) __default_2 none (by rw[staged_length];omega),Znth_indep result k __default_3 (0,0) hk]
  exact hs

private noncomputable def canonical_solver_return_wit_2 : Prop :=
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (__default_3 : (Option Int)),
forall (__default_4 : (Int × Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (Znth ((i * 50) + j) (made_state (result)) (0 : Int)))) (PreH2 : (j < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= m)) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((n - 1) * (m - 1)))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH22 : (CheckedPrefix n m matrix result i j)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  (EX ops_mem : (List (Option Int)), EX result_2 : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib.Spec  n m matrix ((@Option.some (List (Int × Int))) (result_2))) ” &&
  “ ((-1) = ((@Zlength (Int × Int)) (result_2))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (-1))) -> (((Znth (2 * i_2) ops_mem __default_3) = ((@Option.some Int) ((((@Prod.fst Int Int) ((Znth i_2 result_2 __default_4))) + 1)))) ∧ ((Znth ((2 * i_2) + 1) ops_mem __default_3) = ((@Option.some Int) ((((@Prod.snd Int Int) ((Znth i_2 result_2 __default_4))) + 1)))))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 ops_mem))
  ||
  (EX ops_mem_2 : (List (Option Int)),
  “ ((-1) = (-1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib.Spec  n m matrix (@Option.none (List (Int × Int)))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 ops_mem_2))

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  intro matrix matrix_mem n m a ops result i j count __default __default_2 __default_3 __default_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H12 i (by omega) j (by omega))
  simp only[h00.2] at hh H1 ⊢
  simp only[h00.1] at H1
  rw[made_cell result i j (by omega) (by omega)] at H1
  have ht:=mismatch_impossible n m matrix result H21 i j (by omega) H1
  right
  exact ⟨staged_ops result,True.intro,ht,hh⟩

private noncomputable def canonical_solver_partial_solve_wit_2_pure : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((j + 1) < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < (n - 1))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (m - 1))) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * (m - 1)) + j))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix i j result)) (PreH21 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH22 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i matrix_mem __default_2) j) ”
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : (count <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (count >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((j + 1) < m)) (PreH12 : (2 <= n)) (PreH13 : (n <= 50)) (PreH14 : (2 <= m)) (PreH15 : (m <= 50)) (PreH16 : (((@Zlength (List Int)) (matrix)) = n)) (PreH17 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH18 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH19 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH20 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH21 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < (n - 1))) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= (m - 1))) (PreH26 : (count = ((@Zlength (Int × Int)) (result)))) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= ((i * (m - 1)) + j))) (PreH29 : (count <= 2500)) (PreH30 : (ScanOperations n m matrix i j result)) (PreH31 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH32 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i matrix_mem __default_2) j) ”
)

theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_2_pure := by
  change canonical_solver_partial_solve_wit_2_pure
  unfold canonical_solver_partial_solve_wit_2_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default_2 (by omega) (H21 i (by omega) j (by omega))
  change mixed_def (Znth i matrix_mem __default_2) j
  refine ⟨Cell matrix i j,?_⟩
  rw[Znth_indep matrix_mem i __default_2 [] (by omega)]
  exact H21 i (by omega) j (by omega)

private noncomputable def canonical_solver_partial_solve_wit_3_pure : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH2 : ((j + 1) < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : (2 <= m)) (PreH6 : (m <= 50)) (PreH7 : (((@Zlength (List Int)) (matrix)) = n)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH9 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH10 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (m - 1))) (PreH17 : (count = ((@Zlength (Int × Int)) (result)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * (m - 1)) + j))) (PreH20 : (count <= 2500)) (PreH21 : (ScanOperations n m matrix i j result)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default) j) ”
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (count <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (count >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH12 : ((j + 1) < m)) (PreH13 : (2 <= n)) (PreH14 : (n <= 50)) (PreH15 : (2 <= m)) (PreH16 : (m <= 50)) (PreH17 : (((@Zlength (List Int)) (matrix)) = n)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH19 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH20 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH21 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH22 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < (n - 1))) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= (m - 1))) (PreH27 : (count = ((@Zlength (Int × Int)) (result)))) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= ((i * (m - 1)) + j))) (PreH30 : (count <= 2500)) (PreH31 : (ScanOperations n m matrix i j result)) (PreH32 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH33 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default) j) ”
)

theorem proof_of_solver_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_3_pure := by
  change canonical_solver_partial_solve_wit_3_pure
  unfold canonical_solver_partial_solve_wit_3_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H22 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H22 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H22 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H22 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H11 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H11
  change mixed_def (Znth (i+1) matrix_mem __default) j
  refine ⟨Cell matrix (i+1) j,?_⟩
  rw[Znth_indep matrix_mem (i+1) __default [] (by omega)]
  exact H22 (i+1) (by omega) j (by omega)

private noncomputable def canonical_solver_partial_solve_wit_4_pure : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH3 : ((j + 1) < m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : (2 <= m)) (PreH7 : (m <= 50)) (PreH8 : (((@Zlength (List Int)) (matrix)) = n)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH10 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH11 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (m - 1))) (PreH18 : (count = ((@Zlength (Int × Int)) (result)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * (m - 1)) + j))) (PreH21 : (count <= 2500)) (PreH22 : (ScanOperations n m matrix i j result)) (PreH23 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH24 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default) (j + 1)) ”
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (count <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (count >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH12 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH13 : ((j + 1) < m)) (PreH14 : (2 <= n)) (PreH15 : (n <= 50)) (PreH16 : (2 <= m)) (PreH17 : (m <= 50)) (PreH18 : (((@Zlength (List Int)) (matrix)) = n)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH20 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH21 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH22 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH23 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < (n - 1))) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= (m - 1))) (PreH28 : (count = ((@Zlength (Int × Int)) (result)))) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= ((i * (m - 1)) + j))) (PreH31 : (count <= 2500)) (PreH32 : (ScanOperations n m matrix i j result)) (PreH33 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH34 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default) (j + 1)) ”
)

theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_4_pure := by
  change canonical_solver_partial_solve_wit_4_pure
  unfold canonical_solver_partial_solve_wit_4_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H23 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H23 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H23 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H23 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H11 H12 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H11 H12
  change mixed_def (Znth i matrix_mem __default) (j+1)
  refine ⟨Cell matrix i (j+1),?_⟩
  rw[Znth_indep matrix_mem i __default [] (by omega)]
  exact H23 i (by omega) (j+1) (by omega)

private noncomputable def canonical_solver_partial_solve_wit_5_pure : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH4 : ((j + 1) < m)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : (2 <= m)) (PreH8 : (m <= 50)) (PreH9 : (((@Zlength (List Int)) (matrix)) = n)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH11 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH12 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (m - 1))) (PreH19 : (count = ((@Zlength (Int × Int)) (result)))) (PreH20 : ((0 : Int) <= count)) (PreH21 : (count <= ((i * (m - 1)) + j))) (PreH22 : (count <= 2500)) (PreH23 : (ScanOperations n m matrix i j result)) (PreH24 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH25 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default) (j + 1)) ”
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List (Option Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (count <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (count >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1))) ≠ (0 : Int))) (PreH12 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j)) ≠ (0 : Int))) (PreH13 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j)) ≠ (0 : Int))) (PreH14 : ((j + 1) < m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 50)) (PreH17 : (2 <= m)) (PreH18 : (m <= 50)) (PreH19 : (((@Zlength (List Int)) (matrix)) = n)) (PreH20 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default_2))) = m))) (PreH21 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH22 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH23 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < (n - 1))) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= (m - 1))) (PreH29 : (count = ((@Zlength (Int × Int)) (result)))) (PreH30 : ((0 : Int) <= count)) (PreH31 : (count <= ((i * (m - 1)) + j))) (PreH32 : (count <= 2500)) (PreH33 : (ScanOperations n m matrix i j result)) (PreH34 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH35 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  (naive_C_Rules.IntArray2.mixed_full a 50 50 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) ((j + 1)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)) ((j + 1)))))) ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i matrix_mem __default)) (j))))) ((Znth i matrix_mem __default)))) (matrix_mem)))))) __default) (j + 1)) ”
)

theorem proof_of_solver_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_5_pure := by
  change canonical_solver_partial_solve_wit_5_pure
  unfold canonical_solver_partial_solve_wit_5_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H24 i (by omega) j (by omega))
  have h10:=mixed_read_restore matrix_mem (i+1) j (Cell matrix (i+1) j) __default (by omega) (H24 (i+1) (by omega) j (by omega))
  have h01:=mixed_read_restore matrix_mem i (j+1) (Cell matrix i (j+1)) __default (by omega) (H24 i (by omega) (j+1) (by omega))
  have h11:=mixed_read_restore matrix_mem (i+1) (j+1) (Cell matrix (i+1) (j+1)) __default (by omega) (H24 (i+1) (by omega) (j+1) (by omega))
  simp only[h00.2,h10.2,h01.2,h11.2] at hh H11 H12 H13 ⊢
  simp only[h00.1,h10.1,h01.1,h11.1] at H11 H12 H13
  change mixed_def (Znth (i+1) matrix_mem __default) (j+1)
  refine ⟨Cell matrix (i+1) (j+1),?_⟩
  rw[Znth_indep matrix_mem (i+1) __default [] (by omega)]
  exact H24 (i+1) (by omega) (j+1) (by omega)

private noncomputable def canonical_solver_partial_solve_wit_12_pure : Prop :=
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : (j < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (2 <= m)) (PreH5 : (m <= 50)) (PreH6 : (((@Zlength (List Int)) (matrix)) = n)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH8 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH9 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (count = ((@Zlength (Int × Int)) (result)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((n - 1) * (m - 1)))) (PreH19 : (count <= 2500)) (PreH20 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH21 : (CheckedPrefix n m matrix result i j)) (PreH22 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH23 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i matrix_mem __default_2) j) ”
) ∨
(
forall (matrix : (List (List Int))) (matrix_mem : (List (List (Option Int)))) (n : Int) (m : Int) (a : Int) (ops : Int) (result : (List (Int × Int))) (i : Int) (j : Int) (count : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : (count <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (count >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (j < m)) (PreH12 : (2 <= n)) (PreH13 : (n <= 50)) (PreH14 : (2 <= m)) (PreH15 : (m <= 50)) (PreH16 : (((@Zlength (List Int)) (matrix)) = n)) (PreH17 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> (((@Zlength Int) ((Znth row matrix __default))) = m))) (PreH18 : forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < n)) ∧ ((0 : Int) <= col)) ∧ (col < m)) -> ((((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)) ∨ (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))) = 1)))) (PreH19 : (((@Zlength (List (Option Int))) (matrix_mem)) = 50)) (PreH20 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 50)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int)))))) = 50))) (PreH21 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < n)) -> forall (col : Int), ((((0 : Int) <= col) ∧ (col < m)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (matrix_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (matrix) ((@List.nil Int)))) ((0 : Int))))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= m)) (PreH26 : (count = ((@Zlength (Int × Int)) (result)))) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= ((n - 1) * (m - 1)))) (PreH29 : (count <= 2500)) (PreH30 : (ScanOperations n m matrix (n - 1) (0 : Int) result)) (PreH31 : (CheckedPrefix n m matrix result i j)) (PreH32 : (((@Zlength Int) ((made_state (result)))) = 2500)) (PreH33 : (((@Zlength (Option Int)) ((staged_ops (result)))) = 5000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "ops" ) )) # Ptr |-> (ops))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (naive_C_Rules.IntArray2.mixed_full a 50 50 matrix_mem)
  ** (naive_C_Rules.IntArray.full ( &( "made" ) ) 2500 (made_state (result)))
  ** (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops (result)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i matrix_mem __default_2) j) ”
)

theorem proof_of_solver_partial_solve_wit_12_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_12_pure := by
  change canonical_solver_partial_solve_wit_12_pure
  unfold canonical_solver_partial_solve_wit_12_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default_2 (by omega) (H21 i (by omega) j (by omega))
  change mixed_def (Znth i matrix_mem __default_2) j
  refine ⟨Cell matrix i j,?_⟩
  rw[Znth_indep matrix_mem i __default_2 [] (by omega)]
  exact H21 i (by omega) j (by omega)

private noncomputable def canonical_solver_which_implies_wit_1 : Prop :=
(
forall (ops : Int) ,
  (naive_C_Rules.IntArray.undef_full ops 5000)
|--
  (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops ((@List.nil (Int × Int)))))
) ∨
(
forall (ops : Int) ,
  (naive_C_Rules.IntArray.undef_full ops 5000)
|--
  (naive_C_Rules.IntArray.mixed_full ops 5000 (staged_ops ((@List.nil (Int × Int)))))
)

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_which_implies_wit_1 := by
  change canonical_solver_which_implies_wit_1
  unfold canonical_solver_which_implies_wit_1
  right
  intro ops state hh
  rw[staged_nil]
  exact naive_C_Rules.IntArray.undef_full_to_mixed_full ops 5000 state hh

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_proof_manual
