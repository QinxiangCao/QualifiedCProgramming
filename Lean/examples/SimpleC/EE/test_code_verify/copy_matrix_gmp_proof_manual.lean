import SimpleC.EE.test_code_verify.copy_matrix_gmp_goal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.test_code_verify.copy_matrix_gmp_proof_manual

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

theorem proof_of_copy_matrix_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_entail_wit_1 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_entail_wit_1
  left
  intro l r c s rows cols source retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hn : 0 ≤ rows*cols := Int.mul_nonneg H6 H8
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hsize : sizeof(struct "__mpz_struct") = mpz_sizeof := rfl
  rw [hsize, allocation_bytes (rows*cols) hn H11, mpz_sizeof_eq_12]
  simp only [Z.quot, Int.mul_tdiv_cancel _ (by decide : (12:Int) ≠ 0)]
  subst rows; subst cols; subst source
  have hempty : sublist 0 0 l = [] := rfl
  rw [hempty]
  simp only [gmp_array_model.store_array_rec, SimpleC.SL.SeparationLogic.AggregateRules.store_array_rec, SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec]
  split_pure_spatial
  · entailer!
  · entailer!
    repeat' (first | apply And.intro | assumption | omega)

theorem proof_of_copy_matrix_gmp_entail_wit_2 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_entail_wit_2 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_entail_wit_2
  left
  intro l r c s count i destination H1 H2 H3 H4 H5 H6 H7 H8
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (naive_C_Rules.store_array_rec_Zlength Int (mpz_store s) 0 count l)
  pureIntros
  rename_i hlen
  rw [sublist_split 0 (i+1) i l (by omega) (by omega), sublist_single 0 i l (by omega)]
  split_pure_spatial
  · have hs := initialized_snoc destination 0 i (sublist 0 i l) (Znth i l 0)
    change (store_array_rec mpz_store destination 0 i (sublist 0 i l) ** store_Z (destination+i*sizeof(struct "__mpz_struct")) (Znth i l 0)) |-- store_array_rec mpz_store destination 0 (i+1) (sublist 0 i l ++ [Znth i l 0]) at hs
    sep_apply hs
    cancel
  · entailer!
    repeat' (first | apply And.intro | assumption | omega)

theorem proof_of_copy_matrix_gmp_return_wit_1 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_1 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_1
  left
  intro l r c s count i destination H1 H2 H3 H4 H5 H6 H7 H8
  have he : i=count := by omega
  subst i
  prop_apply (naive_C_Rules.store_array_rec_Zlength Int (mpz_store s) 0 count l)
  pureIntros
  rename_i hlen
  rw [sublist_self l count (by omega), ← H2]
  sep_apply (raw_done destination count)
  split_pure_spatial
  · change _ |-- _ ** store_array_rec mpz_store destination 0 count l
    cancel
  · exact fun _ _ => ⟨H3,H7⟩

theorem proof_of_copy_matrix_gmp_partial_solve_wit_1_pure : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_partial_solve_wit_1_pure
  pre_process_default
  have hn : 0 ≤ rows*cols := Int.mul_nonneg PreH5 PreH7
  have he : r*c=rows*cols := by rw [PreH2,PreH3]
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hsize : sizeof(struct "__mpz_struct") = mpz_sizeof := rfl
  rw [he, hsize, allocation_bytes (rows*cols) hn PreH10, mpz_sizeof_eq_12]
  rw [mpz_sizeof_eq_12] at PreH10
  entailer!
  simp only [Z.rem, Int.mul_tmod_left]

theorem proof_of_copy_matrix_gmp_which_implies_wit_1 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_which_implies_wit_1 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_which_implies_wit_1
  left
  intro i count destination H1 H2
  sep_apply (raw_head destination i count H2)
  unfold mpz_raw_header mpz_sizeof
  cancel

theorem proof_of_copy_matrix_gmp_return_wit_2 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_2 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_2
  left
  intro l r c s rows cols source H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  subst rows; subst cols; subst source
  rw [H1]
  prop_apply (naive_C_Rules.store_array_rec_Zlength Int (mpz_store s) 0 0 l)
  pureIntros
  rename_i hlen
  have he : l=[] := by cases l with
    | nil => rfl
    | cons x xs => simp only [Zlength_cons] at hlen; have := Zlength_nonneg xs; omega
  subst l
  change mpz_array s 0 [] |-- _
  have hempty : emp |-- mpz_array 0 0 [] :=
    naive_C_Rules.indexed_seg_empty_intro (mpz_store 0) 0
  sep_apply_right hempty
  entailer!

theorem proof_of_copy_matrix_gmp_return_wit_3 : SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_3 := by
  unfold SimpleC.EE.test_code_verify.copy_matrix_gmp_goal.copy_matrix_gmp_return_wit_3
  left
  intro l r c s rows cols source H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  subst rows; subst cols; subst source
  rw [H1]
  prop_apply (naive_C_Rules.store_array_rec_Zlength Int (mpz_store s) 0 0 l)
  pureIntros
  rename_i hlen
  have he : l=[] := by cases l with
    | nil => rfl
    | cons x xs => simp only [Zlength_cons] at hlen; have := Zlength_nonneg xs; omega
  subst l
  change mpz_array s 0 [] |-- _
  have hempty : emp |-- mpz_array 0 0 [] :=
    naive_C_Rules.indexed_seg_empty_intro (mpz_store 0) 0
  sep_apply_right hempty
  entailer!

end SimpleC.EE.test_code_verify.copy_matrix_gmp_proof_manual
