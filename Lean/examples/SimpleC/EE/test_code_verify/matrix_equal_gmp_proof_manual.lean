import SimpleC.EE.test_code_verify.matrix_equal_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.matrix_equal_gmp_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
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



private noncomputable def canonical_matrix_equal_gmp_entail_wit_1 : Prop :=  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
|--
  “ ((rows * cols) = (rows * cols)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries))) ”
  &&  emp
)

theorem proof_of_matrix_equal_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.matrix_equal_gmp_goal.matrix_equal_gmp_entail_wit_1 := by
  change canonical_matrix_equal_gmp_entail_wit_1
  unfold canonical_matrix_equal_gmp_entail_wit_1
  left
  intro left_entries right_entries left_matrix right_matrix rows cols left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  have hn:=Int.mul_nonneg H1 H3
  have hsp:
    (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
    |-- (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries) := by
    cancel
  have hp0 : ((rows * cols) = (rows * cols)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= (rows * cols)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : ((rows * cols) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : (((rows * cols) * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (rep_matrix left_entries rows cols left_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (rep_matrix right_entries rows cols right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_matrix_equal_gmp_entail_wit_2 : Prop :=  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (count = (rows * cols)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((count > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ ((count > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries))) ”
  &&  emp
)

theorem proof_of_matrix_equal_gmp_entail_wit_2 : SimpleC.EE.test_code_verify.matrix_equal_gmp_goal.matrix_equal_gmp_entail_wit_2 := by
  change canonical_matrix_equal_gmp_entail_wit_2
  unfold canonical_matrix_equal_gmp_entail_wit_2
  left
  intro left_entries right_entries left_matrix right_matrix rows cols left right count i retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro state hh
  have hl:=H13.2.1
  have hr:=H14.2.1
  have he:sublist 0 (i+1) left_entries=sublist 0 (i+1) right_entries:=by
    rw[sublist_split 0 (i+1) i left_entries (by omega) (by omega),sublist_split 0 (i+1) i right_entries (by omega) (by omega),sublist_single 0 i left_entries (by omega),sublist_single 0 i right_entries (by omega),H12,H2]
  have hsp:
    (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
    |-- (mpz_array left count left_entries)
  ** (mpz_array right count right_entries) := by
    cancel
  have hp0 : (count = (rows * cols)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((i + 1) <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (count <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((count * mpz_sizeof) <= UINT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : ((count > (0 : Int)) -> (left ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((count > (0 : Int)) -> (right ≠ (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (rep_matrix left_entries rows cols left_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (rep_matrix right_entries rows cols right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_matrix_equal_gmp_return_wit_1 : Prop :=  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (1 = 1) ” &&
  “ (matrix_eq_on rows cols left_matrix right_matrix) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (matrix_eq_on rows cols left_matrix right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

theorem proof_of_matrix_equal_gmp_return_wit_1 : SimpleC.EE.test_code_verify.matrix_equal_gmp_goal.matrix_equal_gmp_return_wit_1 := by
  change canonical_matrix_equal_gmp_return_wit_1
  unfold canonical_matrix_equal_gmp_return_wit_1
  left
  intro left_entries right_entries left_matrix right_matrix rows cols left right count i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hl:=H10.2.1
  have hr:=H11.2.1
  have he:left_entries=right_entries:=by
    have hh:=H9
    rw[sublist_self left_entries i (by omega),sublist_self right_entries i (by omega)] at hh
    exact hh
  have heq:=rep_functional left_entries rows cols left_matrix right_matrix H10 (by rw[he];exact H11)
  have hsp:
    (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
    |-- (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries) := by
    rw[H2]
    cancel
  have hp0 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (matrix_eq_on rows cols left_matrix right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (rep_matrix left_entries rows cols left_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (rep_matrix right_entries rows cols right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hsp state hh⟩

private noncomputable def canonical_matrix_equal_gmp_return_wit_2 : Prop :=  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

theorem proof_of_matrix_equal_gmp_return_wit_2 : SimpleC.EE.test_code_verify.matrix_equal_gmp_goal.matrix_equal_gmp_return_wit_2 := by
  change canonical_matrix_equal_gmp_return_wit_2
  unfold canonical_matrix_equal_gmp_return_wit_2
  left
  intro left_entries right_entries left_matrix right_matrix rows cols left right count i retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro state hh
  have hneq:=flat_mismatch left_entries right_entries rows cols left_matrix right_matrix i H13 H14 (by omega) (by omega)
  have hsp:
    (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
    |-- (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries) := by
    rw[H5]
    cancel
  have hp0 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ¬((matrix_eq_on rows cols left_matrix right_matrix)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (rep_matrix left_entries rows cols left_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (rep_matrix right_entries rows cols right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hsp state hh⟩

private noncomputable def canonical_matrix_equal_gmp_return_wit_3 : Prop :=  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

theorem proof_of_matrix_equal_gmp_return_wit_3 : SimpleC.EE.test_code_verify.matrix_equal_gmp_goal.matrix_equal_gmp_return_wit_3 := by
  change canonical_matrix_equal_gmp_return_wit_3
  unfold canonical_matrix_equal_gmp_return_wit_3
  left
  intro left_entries right_entries left_matrix right_matrix rows cols left right count i retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro state hh
  have hneq:=flat_mismatch left_entries right_entries rows cols left_matrix right_matrix i H13 H14 (by omega) (by omega)
  have hsp:
    (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
    |-- (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries) := by
    rw[H5]
    cancel
  have hp0 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ¬((matrix_eq_on rows cols left_matrix right_matrix)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (rep_matrix left_entries rows cols left_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (rep_matrix right_entries rows cols right_matrix) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hsp state hh⟩

end SimpleC.EE.test_code_verify.matrix_equal_gmp_proof_manual
