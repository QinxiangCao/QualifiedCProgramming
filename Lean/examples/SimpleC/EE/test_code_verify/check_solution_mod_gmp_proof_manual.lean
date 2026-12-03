import SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.check_solution_mod_gmp_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_check_solution_mod_gmp_entail_wit_1 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  (store_Z ( &( "residue" ) ) (0 : Int))
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  EX sum_value : Int, EX product_value : Int, EX residue_value : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (1 = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  TT && emp 
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

theorem proof_of_check_solution_mod_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_1 := by
  change canonical_check_solution_mod_gmp_entail_wit_1
  unfold canonical_check_solution_mod_gmp_entail_wit_1
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hsp:
    (store_Z ( &( "residue" ) ) (0 : Int))
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (0))
  ** (store_Z ( &( "product" ) ) (0))
  ** (store_Z ( &( "residue" ) ) (0)) := by
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : ((n + 1) = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n > (0 : Int)) -> (aug ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : ((n > (0 : Int)) -> (x ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * (n + 1)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : (rep_matrix original_entries n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : (mat_mod modulus n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * (n + 1)) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨0,0,0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_entail_wit_4 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value_2 : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (0 : Int))) ” &&
  “ (((i * cols) + (0 : Int)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((0 : Int))))
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value_2 : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (0 : Int))) ” &&
  “ (((i * cols) + (0 : Int)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((0 : Int))))
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
)

theorem proof_of_check_solution_mod_gmp_entail_wit_4 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_4 := by
  change canonical_check_solution_mod_gmp_entail_wit_4
  unfold canonical_check_solution_mod_gmp_entail_wit_4
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x product_value residue_value cols i result H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro state hh
  have ha:=H10 (show 0<n from by omega)
  have hx:=H11 (show 0<n from by omega)
  have hsp:
    (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((0 : Int))))
  ** (store_Z ( &( "product" ) ) (product_value))
  ** (store_Z ( &( "residue" ) ) (residue_value)) := by
    simp only[dot_prod,dot_prod_nat,Int.toNat_zero]
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (cols = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : (aug ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (x ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : (((n * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : (i < n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : ((0 : Int) <= ((i * cols) + (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : (((i * cols) + (0 : Int)) < (n * cols)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : ((0 : Int) <= ((i * cols) + n)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp17 : (((i * cols) + n) < (n * cols)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp18 : (result = 1) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp19 : (rep_matrix original_entries n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp20 : (mat_mod modulus n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp21 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp22 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨product_value,residue_value,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_entail_wit_5 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (j + 1))) ” &&
  “ (((i * cols) + (j + 1)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((j + 1))))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (j + 1))) ” &&
  “ (((i * cols) + (j + 1)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((j + 1))))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
)

theorem proof_of_check_solution_mod_gmp_entail_wit_5 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_5 := by
  change canonical_check_solution_mod_gmp_entail_wit_5
  unfold canonical_check_solution_mod_gmp_entail_wit_5
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x residue_value cols i j result H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have hd:=substitution_dot_step original_entries solution_entries n original_matrix solution i j (by rw[←H4];exact H21) H23 (by omega) (by omega)
  have hsp:
    (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((j + 1))))
  ** (store_Z ( &( "product" ) ) (Znth (i*(n+1)+j) original_entries 0*Znth j solution_entries 0))
  ** (store_Z ( &( "residue" ) ) (residue_value)) := by
    rw[hd]
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (cols = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : (aug ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (x ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : (((n * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : (i < n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : ((0 : Int) <= ((i * cols) + (j + 1))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : (((i * cols) + (j + 1)) < (n * cols)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : ((0 : Int) <= ((i * cols) + n)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp17 : (((i * cols) + n) < (n * cols)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp18 : (result = 1) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp19 : (rep_matrix original_entries n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp20 : (mat_mod modulus n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp21 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp22 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨Znth (i*(n+1)+j) original_entries 0*Znth j solution_entries 0,residue_value,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_entail_wit_6_1 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int, EX row : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  EX row : Int,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

theorem proof_of_check_solution_mod_gmp_entail_wit_6_1 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_6_1 := by
  change canonical_check_solution_mod_gmp_entail_wit_6_1
  unfold canonical_check_solution_mod_gmp_entail_wit_6_1
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x product_value cols i j result left_value retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro state hh
  have hj:j=n:=by omega
  have hbad:¬mod_norm_spec modulus (aug_linear_lhs original_matrix solution i n) (Znth (i*cols+n) original_entries 0):=by
    intro hh
    have ha:=H4.2.2
    have hb:=hh.2.2
    change left_value%modulus=dot_prod original_matrix (vector_as_col solution) i 0 j%modulus at ha
    change Znth (i*cols+n) original_entries 0%modulus=dot_prod original_matrix (vector_as_col solution) i 0 n%modulus at hb
    rw[Int.emod_eq_of_lt H4.2.1.1 H4.2.1.2,hj] at ha
    rw[Int.emod_eq_of_lt hh.2.1.1 hh.2.1.2] at hb
    omega
  have hsp:
    (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) left_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod original_matrix (vector_as_col solution) i 0 j))
  ** (store_Z ( &( "product" ) ) (product_value))
  ** (store_Z ( &( "residue" ) ) (left_value)) := by
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (cols = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n > (0 : Int)) -> (aug ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : ((n > (0 : Int)) -> (x ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : (((n * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : (rep_matrix original_entries n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : (mat_mod modulus n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : ((0 : Int) <= (i)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp17 : ((i) < (i + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp18 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) ((i)) (n)) ((@Znth Int) ((((i) * cols) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨dot_prod original_matrix (vector_as_col solution) i 0 j,product_value,left_value,i,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_entail_wit_6_2 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int, EX row : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  EX row : Int,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

theorem proof_of_check_solution_mod_gmp_entail_wit_6_2 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_6_2 := by
  change canonical_check_solution_mod_gmp_entail_wit_6_2
  unfold canonical_check_solution_mod_gmp_entail_wit_6_2
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x product_value cols i j result left_value retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro state hh
  have hj:j=n:=by omega
  have hbad:¬mod_norm_spec modulus (aug_linear_lhs original_matrix solution i n) (Znth (i*cols+n) original_entries 0):=by
    intro hh
    have ha:=H4.2.2
    have hb:=hh.2.2
    change left_value%modulus=dot_prod original_matrix (vector_as_col solution) i 0 j%modulus at ha
    change Znth (i*cols+n) original_entries 0%modulus=dot_prod original_matrix (vector_as_col solution) i 0 n%modulus at hb
    rw[Int.emod_eq_of_lt H4.2.1.1 H4.2.1.2,hj] at ha
    rw[Int.emod_eq_of_lt hh.2.1.1 hh.2.1.2] at hb
    omega
  have hsp:
    (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) left_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod original_matrix (vector_as_col solution) i 0 j))
  ** (store_Z ( &( "product" ) ) (product_value))
  ** (store_Z ( &( "residue" ) ) (left_value)) := by
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (cols = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n > (0 : Int)) -> (aug ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : ((n > (0 : Int)) -> (x ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : (((n * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : (rep_matrix original_entries n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : (mat_mod modulus n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : ((0 : Int) <= (i)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp17 : ((i) < (i + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp18 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) ((i)) (n)) ((@Znth Int) ((((i) * cols) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨dot_prod original_matrix (vector_as_col solution) i 0 j,product_value,left_value,i,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_entail_wit_6_3 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)


theorem proof_of_check_solution_mod_gmp_entail_wit_6_3 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_entail_wit_6_3 := by
  change canonical_check_solution_mod_gmp_entail_wit_6_3
  unfold canonical_check_solution_mod_gmp_entail_wit_6_3
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x product_value cols i j result left_value retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro state hh
  have hj:j=n:=by omega
  have hnext:∀r:Int,0≤r ∧ r<i+1→mod_norm_spec modulus (aug_linear_lhs original_matrix solution r n) (Znth (r*cols+n) original_entries 0):=by
    intro r hr
    by_cases hri:r<i
    · exact H28 r (by omega)
    · have he:r=i:=by omega
      subst r
      change mod_norm_spec modulus (dot_prod original_matrix (vector_as_col solution) i 0 n) _
      rw[hj,H2] at H4
      exact H4
  have hsp:
    (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) left_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod original_matrix (vector_as_col solution) i 0 j))
  ** (store_Z ( &( "product" ) ) (product_value))
  ** (store_Z ( &( "residue" ) ) (left_value)) := by
    cancel
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (cols = (n + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp5 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp6 : ((0 : Int) < modulus) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp7 : ((n > (0 : Int)) -> (aug ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp8 : ((n > (0 : Int)) -> (x ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp9 : ((n * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp10 : (((n * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp11 : ((n * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp12 : (rep_matrix original_entries n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp13 : (mat_mod modulus n cols original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp14 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp15 : (result = 1) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp16 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨dot_prod original_matrix (vector_as_col solution) i 0 j,product_value,left_value,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_return_wit_1 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = (0 : Int)) ” &&
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

theorem proof_of_check_solution_mod_gmp_return_wit_1 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_return_wit_1 := by
  change canonical_check_solution_mod_gmp_return_wit_1
  unfold canonical_check_solution_mod_gmp_return_wit_1
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x cols i result row H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro state hh
  have hc:=H4
  have hrep:=H14
  have hmod:=H15
  have hbad:¬aug_solution_mod modulus n original_matrix solution:=by
    intro hs
    have hr:0≤row ∧ row<n:=by omega
    have he:=hrep.2.2 row n hr (by omega)
    change Znth (row*cols+n) original_entries 0=original_matrix row n at he
    apply H20
    rw[he]
    exact ⟨hmod.1,hmod.2 row n hr (by omega),(hs.2 row hr).symm⟩
  have hsp:
    (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries) := by
    rw[hc]
    cancel
  have hp0 : (result = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : ¬((aug_solution_mod modulus n original_matrix solution)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (rep_matrix original_entries n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : (mat_mod modulus n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_return_wit_2 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = 1) ” &&
  “ (aug_solution_mod modulus n original_matrix solution) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ (aug_solution_mod modulus n original_matrix solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

theorem proof_of_check_solution_mod_gmp_return_wit_2 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_return_wit_2 := by
  change canonical_check_solution_mod_gmp_return_wit_2
  unfold canonical_check_solution_mod_gmp_return_wit_2
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x cols i result H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hc:=H4
  have hrep:=H14
  have hmod:=H15
  have hsol:aug_solution_mod modulus n original_matrix solution:=by
    refine ⟨H8,?_⟩
    intro r hr
    have hh:=H18 r (by omega)
    have he:=hrep.2.2 r n hr (by omega)
    change Znth (r*cols+n) original_entries 0=original_matrix r n at he
    rw[he] at hh
    exact hh.2.2.symm
  have hsp:
    (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries) := by
    rw[hc]
    cancel
  have hp0 : (result = 1) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (aug_solution_mod modulus n original_matrix solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (rep_matrix original_entries n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : (mat_mod modulus n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_return_wit_3 : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = (0 : Int)) ” &&
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

theorem proof_of_check_solution_mod_gmp_return_wit_3 : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_return_wit_3 := by
  change canonical_check_solution_mod_gmp_return_wit_3
  unfold canonical_check_solution_mod_gmp_return_wit_3
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x cols i result row H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro state hh
  have hc:=H5
  have hrep:=H15
  have hmod:=H16
  have hbad:¬aug_solution_mod modulus n original_matrix solution:=by
    intro hs
    have hr:0≤row ∧ row<n:=by omega
    have he:=hrep.2.2 row n hr (by omega)
    change Znth (row*cols+n) original_entries 0=original_matrix row n at he
    apply H21
    rw[he]
    exact ⟨hmod.1,hmod.2 row n hr (by omega),(hs.2 row hr).symm⟩
  have hsp:
    (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
    |-- (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries) := by
    rw[hc]
    cancel
  have hp0 : (result = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : ¬((aug_solution_mod modulus n original_matrix solution)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp2 : (rep_matrix original_entries n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp3 : (mat_mod modulus n (n + 1) original_matrix) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp4 : (rep_vector solution_entries n solution) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp state hh⟩

private noncomputable def canonical_check_solution_mod_gmp_partial_solve_wit_7_pure : Prop :=  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ”
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (result <= 1)) (PreH2 : (result >= (0 : Int))) (PreH3 : (i <= INT_MAX)) (PreH4 : (cols <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j >= n)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (cols = (n + 1))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) (PreH16 : ((0 : Int) < modulus)) (PreH17 : ((n * cols) <= INT_MAX)) (PreH18 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((0 : Int) <= ((i * cols) + j))) (PreH25 : (((i * cols) + j) < (n * cols))) (PreH26 : ((0 : Int) <= ((i * cols) + n))) (PreH27 : (((i * cols) + n) < (n * cols))) (PreH28 : (result = 1)) (PreH29 : (rep_matrix original_entries n cols original_matrix)) (PreH30 : (mat_mod modulus n cols original_matrix)) (PreH31 : (rep_vector solution_entries n solution)) (PreH32 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ”
)

theorem proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure : SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal.check_solution_mod_gmp_partial_solve_wit_7_pure := by
  change canonical_check_solution_mod_gmp_partial_solve_wit_7_pure
  unfold canonical_check_solution_mod_gmp_partial_solve_wit_7_pure
  left
  intro original_matrix solution original_entries solution_entries modulus n p aug x product_value residue_value cols i j result H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro state hh
  have haddr:=SimpleC.SL.CNotation.addr_of_LE_var_not_zero "residue"
  have hp0 : (modulus > (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  have hp1 : (( &( "residue" ) ) ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | rw[←hc];assumption) | (solve | intro r hr;omega) | (solve | simp only[INT_MAX,INT_MIN];omega) | nlinarith
  repeat' (first | assumption | apply And.intro)
end SimpleC.EE.test_code_verify.check_solution_mod_gmp_proof_manual
