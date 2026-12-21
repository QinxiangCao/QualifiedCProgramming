import SimpleC.EE.test_code_verify.create_matrix_gmp_goal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.test_code_verify.create_matrix_gmp_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private theorem allocation_bytes (n : Int) (hn : 0 ≤ n) (hb : n*mpz_sizeof ≤ UINT_MAX) :
    unsigned_last_nbits (n*mpz_sizeof) 32 = n*12 := by
  rw [mpz_sizeof_eq_12]
  apply unsigned_last_nbits_eq
  rw [mpz_sizeof_eq_12] at hb
  norm_num [UINT_MAX, Z.pow] at hb ⊢
  constructor <;> omega

theorem proof_of_create_matrix_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_1 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_1
  right
  intro row_count column_count rows cols retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hn : 0 ≤ rows*cols := Int.mul_nonneg H5 H7
  letI : CEnv := SimpleC.EE.test_code_verify.create_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hsize : sizeof(struct "__mpz_struct") = mpz_sizeof := rfl
  rw [hsize, allocation_bytes (rows*cols) hn H10, mpz_sizeof_eq_12]
  simp only [Z.quot, Int.mul_tdiv_cancel _ (by decide : (12:Int) ≠ 0)]
  subst rows; subst cols
  Exists ([] : List Int)
  have hempty : emp |-- mpz_array retval 0 [] :=
    naive_C_Rules.indexed_seg_empty_intro (mpz_store retval) 0
  sep_apply_right hempty
  split_pure_spatial
  · cancel
  · rw [mpz_sizeof_eq_12] at H10
    entailer!


theorem proof_of_create_matrix_gmp_entail_wit_2 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_2 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_2
  right
  intro row_count column_count entries count matrix i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  Exists (entries ++ [0])
  split_pure_spatial
  · letI : CEnv := SimpleC.EE.test_code_verify.create_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
    have hs : mpz_array matrix i entries ** store_Z (matrix + i * sizeof(struct "__mpz_struct")) 0 |--
        mpz_array matrix (i+1) (entries ++ [0]) := array_snoc matrix i entries 0
    sep_apply hs
    cancel
  · have hl : Zlength (entries ++ [0]) = i+1 := by simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega
    have hz : ∀ index : Int, 0 ≤ index ∧ index < i+1 → Znth index (entries++[0]) 0 = 0 := by
      intro index hi
      by_cases hlt : index < i
      · have he : Znth index (entries++[0]) 0 = Znth index entries 0 :=
          ListLib.app_Znth1 0 entries [0] index (by change 0 ≤ index ∧ index < Zlength entries; omega)
        exact he.trans (H10 index ⟨hi.1, hlt⟩)
      · rw [app_Znth2 _ _ _ _ (by omega)]
        rw [show index-Zlength entries=0 from by omega]
        rfl
    entailer!
    repeat' (first | apply And.intro | assumption | omega)

theorem proof_of_create_matrix_gmp_return_wit_1 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_return_wit_1 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_return_wit_1
  right
  intro row_count column_count entries count matrix i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have he : i=count := by omega
  rw [he]
  sep_apply (raw_done matrix count)
  Exists entries
  rw [← H2]
  split_pure_spatial
  · cancel
  · entailer!
    repeat' (first | apply And.intro | assumption)

theorem proof_of_create_matrix_gmp_return_wit_2 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_return_wit_2 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_return_wit_2
  right
  intro row_count column_count rows cols H1 H2 H3 H4 H5 H6 H7 H8 H9
  subst rows; subst cols
  rw [H1]
  Exists ([] : List Int)
  have hempty : emp |-- mpz_array 0 0 [] :=
    naive_C_Rules.indexed_seg_empty_intro (mpz_store 0) 0
  sep_apply_right hempty
  entailer!

theorem proof_of_create_matrix_gmp_partial_solve_wit_1_pure : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_partial_solve_wit_1_pure
  pre_process_default
  have hn : 0 ≤ rows*cols := Int.mul_nonneg PreH4 PreH6
  letI : CEnv := SimpleC.EE.test_code_verify.create_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hsize : sizeof(struct "__mpz_struct") = mpz_sizeof := rfl
  rw [← PreH2, ← PreH3, hsize, allocation_bytes (rows*cols) hn PreH9, mpz_sizeof_eq_12]
  rw [mpz_sizeof_eq_12] at PreH9
  entailer!
  simp only [Z.rem, Int.mul_tmod_left]

theorem proof_of_create_matrix_gmp_which_implies_wit_1 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_which_implies_wit_1 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_which_implies_wit_1
  left
  intro i count matrix H1 H2
  sep_apply (raw_head matrix i count H2)
  unfold mpz_raw_header mpz_sizeof
  cancel

end SimpleC.EE.test_code_verify.create_matrix_gmp_proof_manual
