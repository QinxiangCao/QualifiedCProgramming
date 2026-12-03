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

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_1
  right
  intro matrix matrix_mem n m __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨staged_length [], made_length [], scan_initial _ _ _, rfl, made_nil.symm, hh.2⟩

-- Auto owns this VC field; retain the checked manual proof without a duplicate export.
theorem proof_of_solver_entail_wit_2_manual : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_2
  intro matrix matrix_mem n m a ops result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  refine ⟨result, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12,
    ?_, le_refl (0 : Int), ?_, H14, H15, ?_, H17, H18, H19, H20, hh⟩
  · change i < n - 1; omega
  · change 0 ≤ m - 1; omega
  · change count ≤ i * (m - 1) + 0; omega

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_5
  right
  intro matrix matrix_mem n m result i j count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hj:j=m-1 := by omega
  rw[hj] at H20
  have ht:=scan_next_row n m matrix i result H20
  refine ⟨ht, ?_, hh.2⟩
  change count ≤ (i + 1) * (m - 1)
  nlinarith

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_1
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

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_2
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

theorem proof_of_solver_entail_wit_6_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_3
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

theorem proof_of_solver_entail_wit_6_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_4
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

theorem proof_of_solver_entail_wit_6_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_6_5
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

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_7
  right
  intro matrix matrix_mem n m result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hi:i=n-1 := by omega
  rw[hi] at H18 H16
  exact ⟨checked_initial _ _ _ _, H18, H16, hh.2⟩

-- Auto owns this VC field; retain the checked manual proof without a duplicate export.
theorem proof_of_solver_entail_wit_8_manual : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_8
  intro matrix matrix_mem n m a ops result i count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  refine ⟨result, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12,
    H1, le_refl (0 : Int), ?_, H14, H15, H16, H17, H18, H19, H20, H21, hh⟩
  change 0 ≤ m; omega

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_9
  right
  intro matrix matrix_mem n m result i j count __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hj:j=m := by omega
  rw[hj] at H21
  have ht:=checked_next_row n m matrix result i H21
  exact ⟨ht, hh.2⟩

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_entail_wit_10
  right
  intro matrix matrix_mem n m a result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H12 i (by omega) j (by omega))
  simp only[h00.2] at hh H1 ⊢
  simp only[h00.1] at H1
  rw[made_cell result i j (by omega) (by omega)] at H1
  have ht:=checked_step n m matrix result i j H22 H1
  exact ⟨result,rfl,rfl,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,(by change 0≤j+1;omega),(by change j+1≤m;omega),H17,H18,H19,H20,H21,ht,H23,H24,hh⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_1
  right
  intro matrix matrix_mem n m result i count __default __default_2 __default_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hi:i=n := by omega
  rw[hi] at H19
  have ht:=checked_complete n m matrix result H18 H19
  refine ⟨?_, ht, hh.2⟩
  intro k hk
  have hlen:Zlength result≤2500 := by omega
  have hs:=staged_pair result k hk hlen
  rw[Znth_indep (staged_ops result) (2*k) __default_2 none (by rw[staged_length];omega),Znth_indep (staged_ops result) (2*k+1) __default_2 none (by rw[staged_length];omega),Znth_indep result k __default_3 (0,0) hk]
  exact hs

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_return_wit_2
  intro matrix matrix_mem n m a ops result i j count __default __default_2 __default_3 __default_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default (by omega) (H12 i (by omega) j (by omega))
  simp only[h00.2] at hh H1 ⊢
  simp only[h00.1] at H1
  rw[made_cell result i j (by omega) (by omega)] at H1
  have ht:=mismatch_impossible n m matrix result H21 i j (by omega) H1
  right
  exact ⟨staged_ops result,True.intro,ht,hh⟩

theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_2_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default_2 (by omega) (H21 i (by omega) j (by omega))
  change mixed_def (Znth i matrix_mem __default_2) j
  refine ⟨Cell matrix i j,?_⟩
  rw[Znth_indep matrix_mem i __default_2 [] (by omega)]
  exact H21 i (by omega) j (by omega)

theorem proof_of_solver_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_3_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_3_pure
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

theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_4_pure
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

theorem proof_of_solver_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_5_pure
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

theorem proof_of_solver_partial_solve_wit_12_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_12_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_partial_solve_wit_12_pure
  right
  intro matrix matrix_mem n m a ops result i j count __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 state hh
  have h00:=mixed_read_restore matrix_mem i j (Cell matrix i j) __default_2 (by omega) (H21 i (by omega) j (by omega))
  change mixed_def (Znth i matrix_mem __default_2) j
  refine ⟨Cell matrix i j,?_⟩
  rw[Znth_indep matrix_mem i __default_2 [] (by omega)]
  exact H21 i (by omega) j (by omega)

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_which_implies_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_goal.solver_which_implies_wit_1
  right
  intro ops state hh
  rw[staged_nil]
  exact naive_C_Rules.IntArray.undef_full_to_mixed_full ops 5000 state hh

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_proof_manual
