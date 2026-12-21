import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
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

theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_2_pure
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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
theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_4_pure
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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
theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_9_pure := by
  unfold SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_9_pure
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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
theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_10_pure := by
  unfold SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_10_pure
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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
theorem proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_11_pure := by
  unfold SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal.test_gauss_solution_mod_gmp_partial_solve_wit_11_pure
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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
