import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_proof_manual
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



private noncomputable def canonical_test_row_roundtrip_mod_gmp_return_wit_1 : Prop :=  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  EX inverse_scale_value_2 : Int, EX inverse_factor_value_2 : Int, EX swapped_matrix_3 : matrix, EX scaled_matrix_3 : matrix, EX eliminated_matrix_3 : matrix, EX after_inverse_elimination_matrix_2 : matrix, EX after_inverse_scale_matrix_2 : matrix, EX restored_matrix_2 : matrix,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2) ” &&
  “ ((0 : Int) <= inverse_factor_value_2) ” &&
  “ (inverse_factor_value_2 < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value_2) modulus) = (0 : Int)) ” &&
  “ (swapped_matrix_3 = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (scaled_matrix_3 = (matrix_row_scale_mod (modulus) (swapped_matrix_3) (row1) (scale_value))) ” &&
  “ (eliminated_matrix_3 = (matrix_row_elim_mod (modulus) (scaled_matrix_3) (row1) (row2) (factor_value))) ” &&
  “ (after_inverse_elimination_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix_3) (row1) (row2) (inverse_factor_value_2))) ” &&
  “ (after_inverse_scale_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix_2) (row1) (inverse_scale_value_2))) ” &&
  “ (restored_matrix_2 = (matrix_row_swap (after_inverse_scale_matrix_2) (row1) (row2))) ” &&
  “ (matrix_eq_on n (n + 1) restored_matrix_2 original_matrix) ” &&
  “ (retval_2 = 1) ”
  &&  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  TT && emp 
|--
  EX inverse_scale_value_2 : Int, EX inverse_factor_value_2 : Int,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2) ” &&
  “ ((0 : Int) <= inverse_factor_value_2) ” &&
  “ (inverse_factor_value_2 < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value_2) modulus) = (0 : Int)) ” &&
  “ (matrix_eq_on n (n + 1) (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value_2))) (row1) (inverse_scale_value_2))) (row1) (row2)) original_matrix) ” &&
  “ (retval_2 = 1) ”
  &&  emp
)

theorem proof_of_test_row_roundtrip_mod_gmp_return_wit_1 : SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal.test_row_roundtrip_mod_gmp_return_wit_1 := by
  change canonical_test_row_roundtrip_mod_gmp_return_wit_1
  unfold canonical_test_row_roundtrip_mod_gmp_return_wit_1
  left
  intro original_matrix original_entries modulus scale_value factor_value n p aug row1 row2 scale factor inverse_scale_value factor_value_2 M M_2 M_3 M_4 after_inverse_scale_matrix left_matrix retval factor_3 factor_2 entries entries_2 entries_3 eliminated_matrix entries_4 scaled_matrix entries_5 swapped_matrix left_entries retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58
  intro state hh
  have hm:(factor_value+factor_value_2)%modulus=0:=by
    rw[←Int.tmod_eq_emod_of_nonneg (show 0≤factor_value+factor_value_2 from by omega)]
    exact H33
  have heq:matrix_eq_on n (n+1) left_matrix original_matrix:=by
    rw[H7,H10,H14,H18,H21,H24]
    exact roundtrip_identity modulus n original_matrix row1 row2 scale_value inverse_scale_value factor_value factor_value_2 (by omega) (by omega) H49 H58 H28 hm
  have hn:retval_2≠0:=fun he=>H4 he heq
  have hr:retval_2=1:=by omega
  have hsp:
    (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
    |-- (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries) := by
    cancel
  have hp0 : (mod_inverse_spec modulus scale_value (inverse_scale_value)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp1 : ((0 : Int) <= (factor_value_2)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp2 : ((factor_value_2) < modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp3 : ((Z.rem (factor_value + (factor_value_2)) modulus) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp4 : ((M) = (matrix_row_swap (original_matrix) (row1) (row2))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp5 : ((M_2) = (matrix_row_scale_mod (modulus) ((M)) (row1) (scale_value))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp6 : ((M_3) = (matrix_row_elim_mod (modulus) ((M_2)) (row1) (row2) (factor_value))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp7 : ((M_4) = (matrix_row_elim_mod (modulus) ((M_3)) (row1) (row2) ((factor_value_2)))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp8 : ((after_inverse_scale_matrix) = (matrix_row_scale_mod (modulus) ((M_4)) (row1) ((inverse_scale_value)))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp9 : ((left_matrix) = (matrix_row_swap ((after_inverse_scale_matrix)) (row1) (row2))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp10 : (matrix_eq_on n (n + 1) (left_matrix) original_matrix) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp11 : (retval_2 = 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  exact ⟨inverse_scale_value,factor_value_2,M,M_2,M_3,M_4,after_inverse_scale_matrix,left_matrix,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp state hh⟩

private noncomputable def canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure : Prop :=  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (aug ≠ (0 : Int))) (PreH5 : (scale ≠ (0 : Int))) (PreH6 : (factor ≠ (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : ( AUXLib.Prime.prime  modulus)) (PreH10 : ((0 : Int) <= row1)) (PreH11 : (row1 < n)) (PreH12 : ((0 : Int) <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 ≠ row2)) (PreH15 : ((0 : Int) < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : ((0 : Int) <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH23 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ” &&
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (scale ≠ (0 : Int))) (PreH12 : (factor ≠ (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : ( AUXLib.Prime.prime  modulus)) (PreH16 : ((0 : Int) <= row1)) (PreH17 : (row1 < n)) (PreH18 : ((0 : Int) <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 ≠ row2)) (PreH21 : ((0 : Int) < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : ((0 : Int) <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : ((0 : Int) <= (n * (n + 1)))) (PreH26 : ((n * (n + 1)) <= INT_MAX)) (PreH27 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH29 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ”
)

theorem proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure : SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal.test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure := by
  change canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure
  unfold canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure
  left
  intro original_matrix original_entries modulus scale_value factor_value n p aug row1 row2 scale factor retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro state hh
  have haddr1:=SimpleC.SL.CNotation.addr_of_LE_var_not_zero "inverse_scale"
  have haddr2:=SimpleC.SL.CNotation.addr_of_LE_var_not_zero "inverse_factor"
  have hneq:(&("inverse_scale"))≠(&("inverse_factor")):=by
    have hd : ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
      |-- “(&("inverse_scale"))≠(&("inverse_factor"))” := by
      by_cases he:(&("inverse_scale"))=(&("inverse_factor"))
      · rw[he]
        sep_apply (naive_C_Rules.dup_undef_store_ptr (&("inverse_factor")))
        entailer!
      · entailer!
    exact hd state hh
  have hp0 : (scale ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp1 : (factor ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp2 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp3 : ( AUXLib.Prime.prime  modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < scale_value) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp5 : (scale_value < modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= factor_value) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp7 : (factor_value < modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp8 : (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp9 : (( &( "inverse_factor" ) ) ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp10 : (( &( "inverse_scale" ) ) ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure : Prop :=  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH2 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH3 : (inverse_scale_ptr ≠ (0 : Int))) (PreH4 : (inverse_factor_ptr ≠ (0 : Int))) (PreH5 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH6 : ((0 : Int) <= inverse_scale_value)) (PreH7 : (inverse_scale_value < modulus)) (PreH8 : ((0 : Int) <= inverse_factor_value)) (PreH9 : (inverse_factor_value < modulus)) (PreH10 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH11 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH12 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH13 : ((n * (n + 1)) > (0 : Int))) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : (scale ≠ (0 : Int))) (PreH18 : (factor ≠ (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n <= 256)) (PreH21 : ( AUXLib.Prime.prime  modulus)) (PreH22 : ((0 : Int) <= row1)) (PreH23 : (row1 < n)) (PreH24 : ((0 : Int) <= row2)) (PreH25 : (row2 < n)) (PreH26 : (row1 ≠ row2)) (PreH27 : ((0 : Int) < scale_value)) (PreH28 : (scale_value < modulus)) (PreH29 : ((0 : Int) <= factor_value)) (PreH30 : (factor_value < modulus)) (PreH31 : ((0 : Int) <= (n * (n + 1)))) (PreH32 : ((n * (n + 1)) <= INT_MAX)) (PreH33 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH34 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH35 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) swapped_matrix) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH9 : (inverse_scale_ptr ≠ (0 : Int))) (PreH10 : (inverse_factor_ptr ≠ (0 : Int))) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH12 : ((0 : Int) <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : ((0 : Int) <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH17 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH18 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (p ≠ (0 : Int))) (PreH22 : (aug ≠ (0 : Int))) (PreH23 : (scale ≠ (0 : Int))) (PreH24 : (factor ≠ (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : ( AUXLib.Prime.prime  modulus)) (PreH28 : ((0 : Int) <= row1)) (PreH29 : (row1 < n)) (PreH30 : ((0 : Int) <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 ≠ row2)) (PreH33 : ((0 : Int) < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : ((0 : Int) <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : ((0 : Int) <= (n * (n + 1)))) (PreH38 : ((n * (n + 1)) <= INT_MAX)) (PreH39 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH41 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) swapped_matrix) ”
)

theorem proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure : SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal.test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure := by
  change canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure
  unfold canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure
  left
  intro original_matrix original_entries modulus scale_value factor_value n p aug row1 row2 scale factor inverse_scale_value inverse_factor_value swapped_matrix retval inverse_scale_ptr inverse_factor_ptr result_entries H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  intro state hh
  have hp:=H35.1
  have hm:mat_mod modulus n (n+1) swapped_matrix:=by
    rw[H1]
    refine ⟨H35.1,?_⟩
    intro i j hi hj
    unfold matrix_row_swap
    split_ifs
    · exact H35.2 row2 j (by omega) hj
    · exact H35.2 row1 j (by omega) hj
    · exact H35.2 i j hi hj
  have hp0 : (retval ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp1 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp2 : (scale ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp3 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp4 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp5 : (modulus > (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (n * (n + 1))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp7 : ((n * (n + 1)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= row1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp9 : (row1 < n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= scale_value) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp11 : (scale_value < modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp12 : (rep_matrix result_entries n (n + 1) swapped_matrix) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  have hp13 : (mat_mod modulus n (n + 1) swapped_matrix) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure : Prop :=  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH3 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH4 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH5 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH6 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH7 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH8 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH9 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH10 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH11 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH12 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH13 : (inverse_scale_ptr ≠ (0 : Int))) (PreH14 : (inverse_factor_ptr ≠ (0 : Int))) (PreH15 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH16 : ((0 : Int) <= inverse_scale_value)) (PreH17 : (inverse_scale_value < modulus)) (PreH18 : ((0 : Int) <= inverse_factor_value)) (PreH19 : (inverse_factor_value < modulus)) (PreH20 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH21 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH22 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH23 : ((n * (n + 1)) > (0 : Int))) (PreH24 : (retval ≠ (0 : Int))) (PreH25 : (p ≠ (0 : Int))) (PreH26 : (aug ≠ (0 : Int))) (PreH27 : (scale ≠ (0 : Int))) (PreH28 : (factor ≠ (0 : Int))) (PreH29 : (2 <= n)) (PreH30 : (n <= 256)) (PreH31 : ( AUXLib.Prime.prime  modulus)) (PreH32 : ((0 : Int) <= row1)) (PreH33 : (row1 < n)) (PreH34 : ((0 : Int) <= row2)) (PreH35 : (row2 < n)) (PreH36 : (row1 ≠ row2)) (PreH37 : ((0 : Int) < scale_value)) (PreH38 : (scale_value < modulus)) (PreH39 : ((0 : Int) <= factor_value)) (PreH40 : (factor_value < modulus)) (PreH41 : ((0 : Int) <= (n * (n + 1)))) (PreH42 : ((n * (n + 1)) <= INT_MAX)) (PreH43 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH44 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH45 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH13 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH16 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH19 : (inverse_scale_ptr ≠ (0 : Int))) (PreH20 : (inverse_factor_ptr ≠ (0 : Int))) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH22 : ((0 : Int) <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : ((0 : Int) <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH27 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH28 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH29 : ((n * (n + 1)) > (0 : Int))) (PreH30 : (retval ≠ (0 : Int))) (PreH31 : (p ≠ (0 : Int))) (PreH32 : (aug ≠ (0 : Int))) (PreH33 : (scale ≠ (0 : Int))) (PreH34 : (factor ≠ (0 : Int))) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : ( AUXLib.Prime.prime  modulus)) (PreH38 : ((0 : Int) <= row1)) (PreH39 : (row1 < n)) (PreH40 : ((0 : Int) <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 ≠ row2)) (PreH43 : ((0 : Int) < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : ((0 : Int) <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : ((0 : Int) <= (n * (n + 1)))) (PreH48 : ((n * (n + 1)) <= INT_MAX)) (PreH49 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH51 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (rep_matrix result_entries_4 n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ” &&
  “ (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”
)

theorem proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure : SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal.test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure := by
  change canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure
  unfold canonical_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure
  left
  intro original_matrix original_entries modulus scale_value factor_value n p aug row1 row2 scale factor inverse_scale_value factor_value_2 M M_2 M_3 after_inverse_elimination_matrix retval inverse_scale_ptr factor_2 entries entries_2 entries_3 eliminated_matrix result_entries H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45
  intro state hh
  have hp:=H45.1
  have hp0 : (retval ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp1 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp2 : (inverse_scale_ptr ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp3 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp4 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp5 : (modulus > (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp6 : ((0 : Int) <= (n * (n + 1))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp7 : ((n * (n + 1)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp8 : ((0 : Int) <= row1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp9 : (row1 < n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp10 : ((0 : Int) <= inverse_scale_value) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp11 : (inverse_scale_value < modulus) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp12 : (rep_matrix result_entries n (n + 1) after_inverse_elimination_matrix) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp13 : (mat_mod modulus n (n + 1) after_inverse_elimination_matrix) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp14 : (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (M) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (factor_value_2))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  have hp15 : (rep_matrix result_entries n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (M) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (factor_value_2))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | simpa only[H1,H2,H5,H8] using H3) | (solve | simpa only[H1,H2,H5,H8] using H4)
  repeat' (first | assumption | apply And.intro)
end SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_proof_manual
