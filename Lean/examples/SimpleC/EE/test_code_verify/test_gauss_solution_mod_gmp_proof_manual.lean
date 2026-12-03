import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model SimpleC.EE.test_code_verify.gmp_ownership_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_test_gauss_solution_mod_gmp_return_wit_4 : Prop :=  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  EX X : vector,
  “ (1 = 1) ” &&
  “ (gauss_success zp n M0 X) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  TT && emp 
|--
  EX X : vector,
  “ (gauss_success zp (0 : Int) M0 X) ”
  &&  emp
)

theorem proof_of_test_gauss_solution_mod_gmp_return_wit_4 : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_return_wit_4 := by
  change canonical_test_gauss_solution_mod_gmp_return_wit_4
  unfold canonical_test_gauss_solution_mod_gmp_return_wit_4
  left
  intro M0 l zp n p aug H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hg:gauss_success zp n M0 (fun _=>0):=by
    constructor
    · refine ⟨by omega,?_⟩
      intro i hi
      omega
    · refine ⟨by omega,?_⟩
      intro i hi
      omega
  have hsp:
    (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
    |-- (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l) := by
    cancel
  have hp0 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (gauss_success zp n M0 (fun _=>0)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  exact ⟨fun _=>0,hp0,hp1,hsp state hh⟩

private noncomputable def canonical_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : Prop :=  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (aug ≠ (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) <= (n * (n + 1)))) (PreH11 : ((n * (n + 1)) <= INT_MAX)) (PreH12 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1) M0)) (PreH15 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((n * (n + 1)) > (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (aug ≠ (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : ( AUXLib.Prime.prime  zp)) (PreH12 : ((0 : Int) <= (n * (n + 1)))) (PreH13 : ((n * (n + 1)) <= INT_MAX)) (PreH14 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : (rep_matrix l n (n + 1) M0)) (PreH17 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_2_pure := by
  change canonical_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure
  unfold canonical_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure
  left
  intro M0 l zp n p aug retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro state hh
  have hp0 : (n = n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp5 : (1 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp6 : ((n * 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp7 : (((n * 1) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : Prop :=  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((n * 1) > (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((@Zlength Int) (entries_2)) = n) ” &&
  “ (retval ≠ retval_2) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1) > (0 : Int))) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (((@Zlength Int) (entries)) = (n * 1))) (PreH8 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH9 : ((n * (n + 1)) > (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (n ≠ (0 : Int))) (PreH12 : (p ≠ (0 : Int))) (PreH13 : (aug ≠ (0 : Int))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : ( AUXLib.Prime.prime  zp)) (PreH18 : ((0 : Int) <= (n * (n + 1)))) (PreH19 : ((n * (n + 1)) <= INT_MAX)) (PreH20 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1) M0)) (PreH23 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (retval ≠ retval_2) ” &&
  “ (((@Zlength Int) (entries_2)) = n) ”
)

theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_4_pure := by
  change canonical_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure
  unfold canonical_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure
  left
  intro M0 l zp n p aug retval retval_2 entries entries_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro state hh
  have hlen:Zlength entries_2=n:=by
    have hd : ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
      |-- “Zlength entries_2=n” := by
      sep_apply (array_length retval_2 n entries_2)
      entailer!
    exact hd state hh
  have hneq:retval≠retval_2:=by
    have hd : ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
      |-- “retval≠retval_2” := by
      sep_apply (arrays_distinct retval retval_2 (n*(n+1)) n l entries_2 H5 (by omega))
      entailer!
    exact hd state hh
  have hp0 : (retval ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (retval_2 ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp2 : (p ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp3 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp4 : (n <= 256) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp5 : (2 <= zp) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp6 : ( AUXLib.Prime.prime  zp) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= (n * (n + 1))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp8 : ((n * (n + 1)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp9 : (rep_matrix l n (n + 1) M0) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp10 : (mat_mod zp n (n + 1) M0) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) (entries_2)) = n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp12 : (retval ≠ retval_2) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : Prop :=  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 1)) (PreH6 : (aug_solution_mod zp n M0 X)) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_9_pure := by
  change canonical_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure
  unfold canonical_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure
  left
  intro M0 l zp n p aug retval retval_2 entries retval_3 M2 l2 solution_entries solution retval_4 entries_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  intro state hh
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp3 : (1 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp4 : ((n * 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp5 : (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp6 : (((n * 1) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : Prop :=  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = (0 : Int))) (PreH6 : ¬((aug_solution_mod zp n M0 X))) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_10_pure := by
  change canonical_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure
  unfold canonical_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure
  left
  intro M0 l zp n p aug retval retval_2 entries retval_3 M2 l2 solution_entries solution retval_4 entries_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  intro state hh
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp3 : (1 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp4 : ((n * 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp5 : (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp6 : (((n * 1) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_3 = (0 : Int))) (PreH6 : (rep_matrix l2 n (n + 1) M2)) (PreH7 : (retval_3 = (0 : Int))) (PreH8 : ((n * 1) > (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (((@Zlength Int) (entries)) = (n * 1))) (PreH11 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH12 : ((n * (n + 1)) > (0 : Int))) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (n ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : ( AUXLib.Prime.prime  zp)) (PreH21 : ((0 : Int) <= (n * (n + 1)))) (PreH22 : ((n * (n + 1)) <= INT_MAX)) (PreH23 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH24 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH25 : (rep_matrix l n (n + 1) M0)) (PreH26 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)


theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_11_pure := by
  change canonical_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure
  unfold canonical_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure
  left
  intro M0 l zp n p aug retval retval_2 entries retval_3 M2 l2 X entries_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro state hh
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp1 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp3 : (1 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp4 : ((n * 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp5 : (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  have hp6 : (((n * 1) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | intro;assumption) | (solve | simp only[Int.mul_one,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)
private noncomputable def canonical_test_gauss_solution_mod_gmp_which_implies_wit_1 : Prop :=  (
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x (n * 1) entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x n entries_2)
) ∨
(
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x (n * 1) entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x n entries_2)
)

theorem proof_of_test_gauss_solution_mod_gmp_which_implies_wit_1 : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_which_implies_wit_1 := by
  change canonical_test_gauss_solution_mod_gmp_which_implies_wit_1
  unfold canonical_test_gauss_solution_mod_gmp_which_implies_wit_1
  left
  intro M0 entries n x
  intro state hh
  have hsp:
    (mpz_array x (n * 1) entries)
    |-- (mpz_array x n (entries)) := by
    simp only[Int.mul_one]
    cancel
  exact ⟨entries,hsp state hh⟩

private noncomputable def canonical_test_gauss_solution_mod_gmp_which_implies_wit_2 : Prop :=
  (
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x n entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x (n * 1) entries_2)
) ∨
(
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x n entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x (n * 1) entries_2)
)



theorem proof_of_test_gauss_solution_mod_gmp_which_implies_wit_2 : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_which_implies_wit_2 := by
  change canonical_test_gauss_solution_mod_gmp_which_implies_wit_2
  unfold canonical_test_gauss_solution_mod_gmp_which_implies_wit_2
  left
  intro M0 entries n x
  intro state hh
  have hsp:
    (mpz_array x n entries)
    |-- (mpz_array x (n * 1) (entries)) := by
    simp only[Int.mul_one]
    cancel
  exact ⟨entries,hsp state hh⟩

end SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_proof_manual
