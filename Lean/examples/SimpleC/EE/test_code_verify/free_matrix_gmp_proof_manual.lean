import SimpleC.EE.test_code_verify.free_matrix_gmp_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.test_code_verify.free_matrix_gmp_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_free_matrix_gmp_entail_wit_1 : Prop :=  (
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  EX w : (List Int),
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ”
  &&  (mpz_raw_range matrix (0 : Int) (0 : Int))
  ** (store_array_rec mpz_store matrix (0 : Int) (rows * cols) w)
) ∨
(
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  EX w : (List Int),
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ”
  &&  (mpz_raw_range matrix (0 : Int) (0 : Int))
  ** (store_array_rec mpz_store matrix (0 : Int) (rows * cols) w)
)

theorem proof_of_free_matrix_gmp_entail_wit_1 : SimpleC.EE.test_code_verify.free_matrix_gmp_goal.free_matrix_gmp_entail_wit_1 := by
  change canonical_free_matrix_gmp_entail_wit_1
  unfold canonical_free_matrix_gmp_entail_wit_1
  left
  intro l rows cols matrix H1 H2 H3 H4 H5 H6 H7 H8
  have hn:0<rows*cols:=by have hh:=Int.mul_nonneg H2 H4;omega
  have hsp:mpz_array matrix (rows*cols) l |-- mpz_raw_range matrix 0 0 ** store_array_rec mpz_store matrix 0 (rows*cols) l:=by
    change store_array_rec mpz_store matrix 0 (rows*cols) l |-- _
    have hh:=naive_C_Rules.toContext.derivable1_trans _ _ _
      (naive_C_Rules.toContext.derivable1_sepcon_emp_r (store_array_rec mpz_store matrix 0 (rows*cols) l))
      (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ h=>h) (raw_empty matrix))
    exact naive_C_Rules.toContext.derivable1_trans _ _ _ hh (by cancel)
  intro st hh
  exact ⟨l,hn,H6,H8 hn,(by change (0:Int)≤0;omega),(by change 0≤rows*cols;omega),hsp st hh⟩

private noncomputable def canonical_free_matrix_gmp_entail_wit_2 : Prop :=  (
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  EX w_2 : (List Int),
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ”
  &&  (mpz_raw_range matrix (0 : Int) (i + 1))
  ** (store_array_rec mpz_store matrix (i + 1) count w_2)
) ∨
(
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (i < count)) (PreH6 : ((0 : Int) < count)) (PreH7 : (count <= INT_MAX)) (PreH8 : (matrix ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  EX w_2 : (List Int),
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ”
  &&  (mpz_raw_range matrix (0 : Int) (i + 1))
  ** (store_array_rec mpz_store matrix (i + 1) count w_2)
)

theorem proof_of_free_matrix_gmp_entail_wit_2 : SimpleC.EE.test_code_verify.free_matrix_gmp_goal.free_matrix_gmp_entail_wit_2 := by
  change canonical_free_matrix_gmp_entail_wit_2
  unfold canonical_free_matrix_gmp_entail_wit_2
  left
  intro matrix w count i size cap ptr H1 H2 H3 H4 H5 H6
  have hsp:
    ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
    |-- mpz_raw_range matrix 0 (i+1) ** store_array_rec mpz_store matrix (i+1) count (sublist 1 (count-i) w):=by
    sep_apply (naive_C_Rules.store_int_undef_store_int (&((matrix+i*sizeof(struct "__mpz_struct")) # "__mpz_struct" ->ₛ "_mp_size")) size)
    sep_apply (naive_C_Rules.store_int_undef_store_int (&((matrix+i*sizeof(struct "__mpz_struct")) # "__mpz_struct" ->ₛ "_mp_alloc")) cap)
    sep_apply (naive_C_Rules.store_ptr_undef_store_ptr (&((matrix+i*sizeof(struct "__mpz_struct")) # "__mpz_struct" ->ₛ "_mp_d")) ptr)
    have hh:=raw_snoc matrix i H5
    dsimp only[mpz_raw_header,mpz_sizeof] at hh
    sep_apply hh
    cancel
  intro st hh
  exact ⟨sublist 1 (count-i) w,H2,H3,H4,(by change 0≤i+1;omega),(by change i+1≤count;omega),hsp st hh⟩

private noncomputable def canonical_free_matrix_gmp_return_wit_1 : Prop :=  (
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  TT && emp 
) ∨
(
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  TT && emp 
)

theorem proof_of_free_matrix_gmp_return_wit_1 : SimpleC.EE.test_code_verify.free_matrix_gmp_goal.free_matrix_gmp_return_wit_1 := by
  change canonical_free_matrix_gmp_return_wit_1
  unfold canonical_free_matrix_gmp_return_wit_1
  left
  intro l rows cols matrix H1 H2 H3 H4 H5 H6 H7 H8
  rw[H1]
  intro st hh
  exact ⟨trivial,array_empty matrix l st hh⟩

private noncomputable def canonical_free_matrix_gmp_return_wit_2 : Prop :=  (
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  TT && emp 
) ∨
(
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  TT && emp 
)

theorem proof_of_free_matrix_gmp_return_wit_2 : SimpleC.EE.test_code_verify.free_matrix_gmp_goal.free_matrix_gmp_return_wit_2 := by
  change canonical_free_matrix_gmp_return_wit_2
  unfold canonical_free_matrix_gmp_return_wit_2
  left
  intro matrix w count i H1 H2 H3 H4 H5 H6
  have he:i=count:=by omega
  subst i
  intro st hh
  exact ⟨trivial,rec_empty matrix count w st hh⟩

private noncomputable def canonical_free_matrix_gmp_which_implies_wit_1 : Prop :=  (
forall (w : (List Int)) (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
) ∨
(
forall (w : (List Int)) (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
)

theorem proof_of_free_matrix_gmp_which_implies_wit_1 : SimpleC.EE.test_code_verify.free_matrix_gmp_goal.free_matrix_gmp_which_implies_wit_1 := by
  change canonical_free_matrix_gmp_which_implies_wit_1
  unfold canonical_free_matrix_gmp_which_implies_wit_1
  left
  intro w i count matrix H1 H2
  exact rec_head matrix i count w H2

end SimpleC.EE.test_code_verify.free_matrix_gmp_proof_manual
