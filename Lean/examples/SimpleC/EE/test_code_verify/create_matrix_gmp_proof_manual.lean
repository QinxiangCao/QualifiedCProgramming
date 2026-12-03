import SimpleC.EE.test_code_verify.create_matrix_gmp_goal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.test_code_verify.create_matrix_gmp_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private theorem allocation_bytes (n : Int) (hn : 0 ≤ n) (hb : n*mpz_sizeof ≤ UINT_MAX) :
    unsigned_last_nbits (n*sizeof(struct "__mpz_struct")) 32 = n*12 := by
  rw [sizeof_mpz_struct]
  apply unsigned_last_nbits_eq
  rw [mpz_sizeof_eq_12] at hb
  norm_num [UINT_MAX, Z.pow] at hb ⊢
  constructor <;> omega

theorem proof_of_create_matrix_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_1 := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_entail_wit_1
  right
  intro row_count column_count rows cols retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hn : 0 ≤ rows*cols := Int.mul_nonneg H5 H7
  rw [allocation_bytes (rows*cols) hn H10, mpz_sizeof_eq_12]
  simp only [Z.quot, Int.mul_tdiv_cancel _ (by decide : (12:Int) ≠ 0)]
  subst rows; subst cols
  Exists ([] : List Int)
  unfold mpz_array SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec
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
  · sep_apply (array_snoc matrix i entries 0)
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
  unfold mpz_raw_range
  simp only [Int.sub_self, Int.toNat_zero, SimpleC.SL.SeparationLogic.AggregateRules.store_undef_array_rec, SimpleC.SL.CommonAssertion.DerivedPredSig.store_undef_array_rec]
  pureIntros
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
  unfold mpz_array SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec
  entailer!

theorem proof_of_create_matrix_gmp_partial_solve_wit_1_pure : SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.test_code_verify.create_matrix_gmp_goal.create_matrix_gmp_partial_solve_wit_1_pure
  pre_process_default
  have hn : 0 ≤ rows*cols := Int.mul_nonneg PreH4 PreH6
  rw [← PreH2, ← PreH3, allocation_bytes (rows*cols) hn PreH9, mpz_sizeof_eq_12]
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
