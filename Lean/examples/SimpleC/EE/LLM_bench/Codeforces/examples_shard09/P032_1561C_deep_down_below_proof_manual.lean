import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option maxHeartbeats 400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

private noncomputable def canonical_sift_caves_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= hi)) (PreH7 : (hi < n)) (PreH8 : (HeapOrderedExceptAtFrom requirements root hi root)) ,
  (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
|--
  (EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now))
  ||
  (EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ ((((2 * root) + 1) <= hi) -> ((Znth ((2 * root) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now (0 : Int)))) ” &&
  “ ((((2 * root) + 2) <= hi) -> ((Znth ((2 * root) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now))

theorem proof_of_sift_caves_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_1 := by
  change canonical_sift_caves_entail_wit_1
  unfold canonical_sift_caves_entail_wit_1
  intro requirements gains n req gain root hi H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  left
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
    |-- (naive_C_Rules.Int64Array.full req n (requirements))
  ** (naive_C_Rules.Int64Array.full gain n (gains)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= ((2 * root) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (((2 * root) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (ParallelPermutation requirements gains (requirements) (gains)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : (HeapOrderedExceptAtFrom (requirements) root hi root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (((@sublist Int) ((hi + 1)) (n) ((requirements))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) ((gains))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements,gains,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) < (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root) + 1) + 1)) ” &&
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root) + 1) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root) + 1) + 1)) ” &&
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root) + 1) + 1)) ” &&
  “ ((Znth (((2 * root) + 1) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_1 := by
  change canonical_sift_caves_entail_wit_2_1
  unfold canonical_sift_caves_entail_wit_2_1
  intro requirements gains n req gain root hi requirements_now gains_now H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hchildexpr:(2*root+1)+1=2*root+2:=by omega
  have hc:SelectedLargerChild requirements_now root hi (2*root+2):=by
    refine ⟨Or.inr rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
  left
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= (((2 * root) + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : ((((2 * root) + 1) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) root hi (((2 * root) + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (HeapOrderedExceptAtFrom (requirements_now) root hi root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) < (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi (((2 * root_2) + 1) + 1)) ” &&
  “ ((Znth (((2 * root_2) + 1) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_2 := by
  change canonical_sift_caves_entail_wit_2_2
  unfold canonical_sift_caves_entail_wit_2_2
  intro requirements gains n req gain root hi requirements_now gains_now root_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hchildexpr:(2*root_2+1)+1=2*root_2+2:=by omega
  have hc:SelectedLargerChild requirements_now root_2 hi (2*root_2+2):=by
    refine ⟨Or.inr rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
  have hedge:Znth (2*root_2+2) requirements_now 0≤Znth (Z.quot (root_2-1) 2) requirements_now 0:=H17 (by omega)
  right
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- ((( &( "root" ) )) # Int |-> ((root_2)))
  ** (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((root_2) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= (((2 * root_2) + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : ((((2 * root_2) + 1) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) (root_2) hi (((2 * root_2) + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((Znth (((2 * root_2) + 1) + 1) (requirements_now) (0 : Int)) <= (Znth (Z.quot ((root_2) - 1) 2) (requirements_now) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (HeapOrderedExceptAtFrom (requirements_now) root hi (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,root_2,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2) + 1)) ” &&
  “ ((Znth ((2 * root_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_3 := by
  change canonical_sift_caves_entail_wit_2_3
  unfold canonical_sift_caves_entail_wit_2_3
  intro requirements gains n req gain root hi requirements_now gains_now root_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hchildexpr:(2*root_2+1)+1=2*root_2+2:=by omega
  have hc:SelectedLargerChild requirements_now root_2 hi (2*root_2+1):=by
    refine ⟨Or.inl rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
  have hedge:Znth (2*root_2+1) requirements_now 0≤Znth (Z.quot (root_2-1) 2) requirements_now 0:=H15 (by omega)
  right
  have hsp :
    ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- ((( &( "root" ) )) # Int |-> ((root_2)))
  ** (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((root_2) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= ((2 * root_2) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (((2 * root_2) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) (root_2) hi ((2 * root_2) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((Znth ((2 * root_2) + 1) (requirements_now) (0 : Int)) <= (Znth (Z.quot ((root_2) - 1) 2) (requirements_now) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (HeapOrderedExceptAtFrom (requirements_now) root hi (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,root_2,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) > hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ ((Znth ((2 * root) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_4 := by
  change canonical_sift_caves_entail_wit_2_4
  unfold canonical_sift_caves_entail_wit_2_4
  intro requirements gains n req gain root hi requirements_now gains_now H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro state hh
  have hchildexpr:(2*root+1)+1=2*root+2:=by omega
  have hc:SelectedLargerChild requirements_now root hi (2*root+1):=by
    refine ⟨Or.inl rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
  left
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= ((2 * root) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (((2 * root) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) root hi ((2 * root) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (HeapOrderedExceptAtFrom (requirements_now) root hi root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) >= (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ ((Znth ((2 * root) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_5 := by
  change canonical_sift_caves_entail_wit_2_5
  unfold canonical_sift_caves_entail_wit_2_5
  intro requirements gains n req gain root hi requirements_now gains_now H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hchildexpr:(2*root+1)+1=2*root+2:=by omega
  have hc:SelectedLargerChild requirements_now root hi (2*root+1):=by
    refine ⟨Or.inl rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root+1)+1=2*root+2 by omega] at H1
      omega
  left
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= ((2 * root) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (((2 * root) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) root hi ((2 * root) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (HeapOrderedExceptAtFrom (requirements_now) root hi root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_2_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) >= (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2) + 1)) ” &&
  “ ((Znth ((2 * root_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2))

theorem proof_of_sift_caves_entail_wit_2_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_2_6 := by
  change canonical_sift_caves_entail_wit_2_6
  unfold canonical_sift_caves_entail_wit_2_6
  intro requirements gains n req gain root hi requirements_now gains_now root_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hchildexpr:(2*root_2+1)+1=2*root_2+2:=by omega
  have hc:SelectedLargerChild requirements_now root_2 hi (2*root_2+1):=by
    refine ⟨Or.inl rfl,by omega,?_,?_⟩
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
    · intro h;try simp only[show (2*root_2+1)+1=2*root_2+2 by omega] at H1
      omega
  have hedge:Znth (2*root_2+1) requirements_now 0≤Znth (Z.quot (root_2-1) 2) requirements_now 0:=H16 (by omega)
  right
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- ((( &( "root" ) )) # Int |-> ((root_2)))
  ** (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((root_2) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= ((2 * root_2) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (((2 * root_2) + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (SelectedLargerChild (requirements_now) (root_2) hi ((2 * root_2) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((Znth ((2 * root_2) + 1) (requirements_now) (0 : Int)) <= (Znth (Z.quot ((root_2) - 1) 2) (requirements_now) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (HeapOrderedExceptAtFrom (requirements_now) root hi (root_2)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,root_2,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX child_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root < child_2) ” &&
  “ (child_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2) ” &&
  “ ((((2 * child_2) + 1) <= hi) -> ((Znth ((2 * child_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * child_2) + 2) <= hi) -> ((Znth ((2 * child_2) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int |-> (child_2))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now))))) ” &&
  “ (root < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

theorem proof_of_sift_caves_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_3_1 := by
  change canonical_sift_caves_entail_wit_3_1
  unfold canonical_sift_caves_entail_wit_3_1
  left
  intro requirements gains n req gain root hi requirements_now gains_now child H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hc:=selected_parent requirements_now root hi child (by omega) H12
  have hperm:ParallelPermutation requirements gains (swapAt requirements_now root child 0) (swapAt gains_now root child 0):=
    H13.trans (parallel_swap requirements_now gains_now root child (by omega) (by omega) (by omega))
  have hheap:=heap_swap requirements_now root root hi child (by omega) (by omega) (by omega)
    H12 H1 H14 (by
      intro hr hp
      have hx:=parent_bounds root hr;omega)
  have hdesc:∀d,d=2*child+1 ∨ d=2*child+2 → d≤hi →
      Znth d (swapAt requirements_now root child 0) 0≤Znth (Z.quot (child-1) 2) (swapAt requirements_now root child 0) 0:=by
    intro d hd hh
    rw[show Z.quot (child-1) 2=(child-1)/2 from Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact heap_swap_descendant requirements_now root root hi child d (by omega) (by omega) (by omega)
      H12 H14 hd hh
  have hdl:=hdesc (2*child+1) (Or.inl rfl)
  have hdr:=hdesc (2*child+2) (Or.inr rfl)
  have hrs:sublist (hi+1) n (swapAt requirements_now root child 0)=sublist (hi+1) n requirements:=
    (swap_suffix requirements_now root child (hi+1) n 0 (by omega) (by omega) (by omega)).trans H15
  have hgs:sublist (hi+1) n (swapAt gains_now root child 0)=sublist (hi+1) n gains:=
    (swap_suffix gains_now root child (hi+1) n 0 (by omega) (by omega) (by omega)).trans H16
  have hsp :
    (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
    |-- ((( &( "child" ) )) # Int |-> ((child)))
  ** (naive_C_Rules.Int64Array.full req n ((swapAt requirements_now root child 0)))
  ** (naive_C_Rules.Int64Array.full gain n ((swapAt gains_now root child 0)))
  ** ((( &( "t" ) )) # Int64 |->_) := by
    unfold swapAt
    sep_apply (naive_C_Rules.store_int64_undef_store_int64 (&("t")) (Znth root gains_now 0))
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (((swapAt requirements_now root child 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (((swapAt gains_now root child 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root < (child)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((child) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (ParallelPermutation requirements gains ((swapAt requirements_now root child 0)) ((swapAt gains_now root child 0))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (HeapOrderedExceptAtFrom ((swapAt requirements_now root child 0)) root hi (child)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((((2 * (child)) + 1) <= hi) -> ((Znth ((2 * (child)) + 1) ((swapAt requirements_now root child 0)) (0 : Int)) <= (Znth (Z.quot ((child) - 1) 2) ((swapAt requirements_now root child 0)) (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : ((((2 * (child)) + 2) <= hi) -> ((Znth ((2 * (child)) + 2) ((swapAt requirements_now root child 0)) (0 : Int)) <= (Znth (Z.quot ((child) - 1) 2) ((swapAt requirements_now root child 0)) (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) (((swapAt requirements_now root child 0)))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) (((swapAt gains_now root child 0)))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨(swapAt requirements_now root child 0),(swapAt gains_now root child 0),child,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_sift_caves_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root_2 gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX child_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child_2) ” &&
  “ (child_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2) ” &&
  “ ((((2 * child_2) + 1) <= hi) -> ((Znth ((2 * child_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * child_2) + 2) <= hi) -> ((Znth ((2 * child_2) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int |-> (child_2))
  ** (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now))))) ” &&
  “ (root_2 < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

theorem proof_of_sift_caves_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_entail_wit_3_2 := by
  change canonical_sift_caves_entail_wit_3_2
  unfold canonical_sift_caves_entail_wit_3_2
  left
  intro requirements gains n req gain root hi requirements_now gains_now root_2 child H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hc:=selected_parent requirements_now root_2 hi child (by omega) H12
  have hperm:ParallelPermutation requirements gains (swapAt requirements_now root_2 child 0) (swapAt gains_now root_2 child 0):=
    H14.trans (parallel_swap requirements_now gains_now root_2 child (by omega) (by omega) (by omega))
  have hheap:=heap_swap requirements_now root root_2 hi child (by omega) (by omega) (by omega)
    H12 H1 H15 (by
      intro hr hp
      have hq:Z.quot (root_2-1) 2=(root_2-1)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
      rw[←hq];exact H13)
  have hdesc:∀d,d=2*child+1 ∨ d=2*child+2 → d≤hi →
      Znth d (swapAt requirements_now root_2 child 0) 0≤Znth (Z.quot (child-1) 2) (swapAt requirements_now root_2 child 0) 0:=by
    intro d hd hh
    rw[show Z.quot (child-1) 2=(child-1)/2 from Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact heap_swap_descendant requirements_now root root_2 hi child d (by omega) (by omega) (by omega)
      H12 H15 hd hh
  have hdl:=hdesc (2*child+1) (Or.inl rfl)
  have hdr:=hdesc (2*child+2) (Or.inr rfl)
  have hrs:sublist (hi+1) n (swapAt requirements_now root_2 child 0)=sublist (hi+1) n requirements:=
    (swap_suffix requirements_now root_2 child (hi+1) n 0 (by omega) (by omega) (by omega)).trans H16
  have hgs:sublist (hi+1) n (swapAt gains_now root_2 child 0)=sublist (hi+1) n gains:=
    (swap_suffix gains_now root_2 child (hi+1) n 0 (by omega) (by omega) (by omega)).trans H17
  have hsp :
    (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root_2 gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
    |-- ((( &( "child" ) )) # Int |-> ((child)))
  ** (naive_C_Rules.Int64Array.full req n ((swapAt requirements_now root_2 child 0)))
  ** (naive_C_Rules.Int64Array.full gain n ((swapAt gains_now root_2 child 0)))
  ** ((( &( "t" ) )) # Int64 |->_) := by
    unfold swapAt
    sep_apply (naive_C_Rules.store_int64_undef_store_int64 (&("t")) (Znth root_2 gains_now 0))
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (((swapAt requirements_now root_2 child 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (((swapAt gains_now root_2 child 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (root <= root_2) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (root_2 < (child)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((child) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (hi < n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (ParallelPermutation requirements gains ((swapAt requirements_now root_2 child 0)) ((swapAt gains_now root_2 child 0))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (HeapOrderedExceptAtFrom ((swapAt requirements_now root_2 child 0)) root hi (child)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((((2 * (child)) + 1) <= hi) -> ((Znth ((2 * (child)) + 1) ((swapAt requirements_now root_2 child 0)) (0 : Int)) <= (Znth (Z.quot ((child) - 1) 2) ((swapAt requirements_now root_2 child 0)) (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : ((((2 * (child)) + 2) <= hi) -> ((Znth ((2 * (child)) + 2) ((swapAt requirements_now root_2 child 0)) (0 : Int)) <= (Znth (Z.quot ((child) - 1) 2) ((swapAt requirements_now root_2 child 0)) (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (((@sublist Int) ((hi + 1)) (n) (((swapAt requirements_now root_2 child 0)))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (((@sublist Int) ((hi + 1)) (n) (((swapAt gains_now root_2 child 0)))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨(swapAt requirements_now root_2 child 0),(swapAt gains_now root_2 child 0),child,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_sift_caves_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

theorem proof_of_sift_caves_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_return_wit_1 := by
  change canonical_sift_caves_return_wit_1
  unfold canonical_sift_caves_return_wit_1
  left
  intro requirements gains n req gain root hi requirements_now gains_now child H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro state hh
  have hheap:=heap_stop requirements_now root hi root child H14 H12 H1
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (HeapParentsFrom (requirements_now) root hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_sift_caves_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

theorem proof_of_sift_caves_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_return_wit_2 := by
  change canonical_sift_caves_return_wit_2
  unfold canonical_sift_caves_return_wit_2
  left
  intro requirements gains n req gain root hi requirements_now gains_now root_2 child H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hheap:=heap_stop requirements_now root hi root_2 child H15 H12 H1
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (HeapParentsFrom (requirements_now) root hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_sift_caves_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

theorem proof_of_sift_caves_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_return_wit_3 := by
  change canonical_sift_caves_return_wit_3
  unfold canonical_sift_caves_return_wit_3
  left
  intro requirements gains n req gain root hi requirements_now gains_now H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro state hh
  have hheap:=heap_leaf requirements_now root hi root H13 H1
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (HeapParentsFrom (requirements_now) root hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_sift_caves_return_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

theorem proof_of_sift_caves_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sift_caves_return_wit_4 := by
  change canonical_sift_caves_return_wit_4
  unfold canonical_sift_caves_return_wit_4
  left
  intro requirements gains n req gain root hi requirements_now gains_now root_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hheap:=heap_leaf requirements_now root hi root_2 H13 H1
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (HeapParentsFrom (requirements_now) root hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@sublist Int) ((hi + 1)) (n) ((requirements_now))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@sublist Int) ((hi + 1)) (n) ((gains_now))) = ((@sublist Int) ((hi + 1)) (n) (gains))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_sort_caves_safety_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”
)

theorem proof_of_sort_caves_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_safety_wit_1 := by
  change canonical_sort_caves_safety_wit_1
  unfold canonical_sort_caves_safety_wit_1
  left
  intro requirements gains req gain n H1 H2 H3 H4
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hp0 : (((Z.quot n 2) - 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : ((INT_MIN) <= ((Z.quot n 2) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_sort_caves_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
|--
  EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((-1) <= ((Z.quot n 2) - 1)) ” &&
  “ (((Z.quot n 2) - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapParentsFrom requirements_now (((Z.quot n 2) - 1) + 1) (n - 1)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements (((Z.quot n 2) - 1) + 1) (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements gains) ” &&
  “ ((-1) <= ((Z.quot n 2) - 1)) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_1 := by
  change canonical_sort_caves_entail_wit_1
  unfold canonical_sort_caves_entail_wit_1
  left
  intro requirements gains req gain n H1 H2 H3 H4
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hheap:=heap_vacuous requirements n
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements)
  ** (naive_C_Rules.Int64Array.full gain n gains)
    |-- (naive_C_Rules.Int64Array.full req n (requirements))
  ** (naive_C_Rules.Int64Array.full gain n (gains)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((requirements))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) ((gains))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((-1) <= ((Z.quot n 2) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (((Z.quot n 2) - 1) <= ((Z.quot n 2) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (ParallelPermutation requirements gains (requirements) (gains)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (HeapParentsFrom (requirements) (((Z.quot n 2) - 1) + 1) (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements,gains,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_sort_caves_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root (n - 1) root) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  TT && emp 
|--
  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1) root) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_2 := by
  change canonical_sort_caves_entail_wit_2
  unfold canonical_sort_caves_entail_wit_2
  left
  intro requirements gains req gain n requirements_now gains_now root H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hheap:=heap_except_previous requirements_now root (n-1) H11
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((0 : Int) <= root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (root <= ((Z.quot n 2) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (HeapOrderedExceptAtFrom (requirements_now) root (n - 1) root) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_sort_caves_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_2 : (List Int)) (gains_2 : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_2 gains_2 requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_2)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_2)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_2)) = n)) (PreH12 : (((@Zlength Int) (gains_2)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_2 gains_2)) (PreH16 : (HeapOrderedExceptAtFrom requirements_2 root (n - 1) root)) ,
  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((-1) <= (root - 1)) ” &&
  “ ((root - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapParentsFrom requirements_now_2 ((root - 1) + 1) (n - 1)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_2 : (List Int)) (gains_2 : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_2 gains_2 requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_2)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_2)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_2)) = n)) (PreH12 : (((@Zlength Int) (gains_2)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_2 gains_2)) (PreH16 : (HeapOrderedExceptAtFrom requirements_2 root (n - 1) root)) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_after ((root - 1) + 1) (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_3 := by
  change canonical_sort_caves_entail_wit_3
  unfold canonical_sort_caves_entail_wit_3
  left
  intro requirements gains req gain n requirements_2 gains_2 root requirements_after gains_after H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hperm:=H15.trans H3
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_after))
  ** (naive_C_Rules.Int64Array.full gain n (gains_after)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((requirements_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) ((gains_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((-1) <= (root - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((root - 1) <= ((Z.quot n 2) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (ParallelPermutation requirements gains (requirements_after) (gains_after)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (HeapParentsFrom (requirements_after) ((root - 1) + 1) (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_after,gains_after,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_sort_caves_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (n - 1)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_now gains_now (n - 1)) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_4 := by
  change canonical_sort_caves_entail_wit_4
  unfold canonical_sort_caves_entail_wit_4
  left
  intro requirements gains req gain n requirements_now gains_now root H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr:root+1=0:=by omega
  have hheap:HeapSortState requirements gains requirements_now gains_now (n-1):=by
    refine ⟨by omega,by omega,H10,?_,?_,?_⟩
    · simpa only[hr] using H11
    · rw[H6,Int.sub_add_cancel,Zsublist_nil _ n n (le_refl _)]
      trivial
    · intro p q hp hq;omega
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((0 : Int) <= (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((n - 1) <= (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (HeapSortState requirements gains (requirements_now) (gains_now) (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_sort_caves_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) gains_now (0 : Int))))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ (1 <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (requirements_now_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now_2 (0 : Int)) <= (Znth q requirements_now_2 (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth q ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now))))))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_5 := by
  change canonical_sort_caves_entail_wit_5
  unfold canonical_sort_caves_entail_wit_5
  left
  intro requirements gains req gain n requirements_now gains_now hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hx:=heap_extract requirements gains requirements_now gains_now hi (by omega) H10
  have hheap:=hx.1
  have hsort:ListLib.increasing (sublist hi n (swapAt requirements_now 0 hi 0)):=by simpa only[H6] using hx.2.1
  have hcross:∀p q,(((0≤p ∧ p<hi) ∧ hi≤q) ∧ q<n) → Znth p (swapAt requirements_now 0 hi 0) 0≤Znth q (swapAt requirements_now 0 hi 0) 0:=by
    intro p q h;exact hx.2.2 p q (by omega) (by omega)
  have hperm:ParallelPermutation requirements gains (swapAt requirements_now 0 hi 0) (swapAt gains_now 0 hi 0):=
    H10.2.2.1.trans (parallel_swap requirements_now gains_now 0 hi (by omega) (by omega) (by omega))
  have hsp :
    (naive_C_Rules.Int64Array.full gain n ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))
  ** (naive_C_Rules.Int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) gains_now (0 : Int))))
    |-- (naive_C_Rules.Int64Array.full req n ((swapAt requirements_now 0 hi 0)))
  ** (naive_C_Rules.Int64Array.full gain n ((swapAt gains_now 0 hi 0)))
  ** ((( &( "t" ) )) # Int64 |->_) := by
    unfold swapAt
    sep_apply (naive_C_Rules.store_int64_undef_store_int64 (&("t")) (Znth 0 gains_now 0))
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) (((swapAt requirements_now 0 hi 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) (((swapAt gains_now 0 hi 0)))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : (1 <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : (hi <= (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (ParallelPermutation requirements gains ((swapAt requirements_now 0 hi 0)) ((swapAt gains_now 0 hi 0))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : (HeapOrderedExceptAtFrom ((swapAt requirements_now 0 hi 0)) (0 : Int) (hi - 1) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (increasing ((@sublist Int) (hi) (n) (((swapAt requirements_now 0 hi 0))))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p ((swapAt requirements_now 0 hi 0)) (0 : Int)) <= (Znth q ((swapAt requirements_now 0 hi 0)) (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨(swapAt requirements_now 0 hi 0),(swapAt gains_now 0 hi 0),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp state hh⟩

private noncomputable def canonical_sort_caves_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_2 : (List Int)) (gains_2 : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_2 gains_2 requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_2)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_2)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_2)) = n)) (PreH12 : (((@Zlength Int) (gains_2)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_2 gains_2)) (PreH16 : (HeapOrderedExceptAtFrom requirements_2 (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_2)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_2 (0 : Int)) <= (Znth q requirements_2 (0 : Int))))) ,
  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= (hi - 1)) ” &&
  “ ((hi - 1) <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (hi - 1)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_now_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_2 : (List Int)) (gains_2 : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_2 gains_2 requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_2)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_2)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_2)) = n)) (PreH12 : (((@Zlength Int) (gains_2)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_2 gains_2)) (PreH16 : (HeapOrderedExceptAtFrom requirements_2 (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_2)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_2 (0 : Int)) <= (Znth q requirements_2 (0 : Int))))) ,
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_after gains_after (hi - 1)) ”
  &&  emp
)

theorem proof_of_sort_caves_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_entail_wit_6 := by
  change canonical_sort_caves_entail_wit_6
  unfold canonical_sort_caves_entail_wit_6
  left
  intro requirements gains req gain n requirements_2 gains_2 hi requirements_after gains_after H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hheap:=heap_after_sift requirements gains requirements_2 gains_2 requirements_after gains_after hi
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) H15 H3 H4
    (by simpa only[H1,H11,Int.sub_add_cancel] using H5)
    (by simpa only[H11] using H17) (by intro p q hp hq;exact H18 p q (by omega))
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_after))
  ** (naive_C_Rules.Int64Array.full gain n (gains_after)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) (requirements)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) (gains)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((requirements_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : (((@Zlength Int) ((gains_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((0 : Int) <= (hi - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((hi - 1) <= (n - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : (HeapSortState requirements gains (requirements_after) (gains_after) (hi - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_after,gains_after,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_sort_caves_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (increasing requirements_after) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  TT && emp 
|--
  “ (increasing requirements_now) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ”
  &&  emp
)

theorem proof_of_sort_caves_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_return_wit_1 := by
  change canonical_sort_caves_return_wit_1
  unfold canonical_sort_caves_return_wit_1
  left
  intro requirements gains req gain n requirements_now gains_now hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hzero:hi=0:=by omega
  have hsort:=heap_finish requirements gains requirements_now gains_now (by simpa only[hzero] using H10)
  have hperm:=H10.2.2.1
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_now))
  ** (naive_C_Rules.Int64Array.full gain n (gains_now)) := by
    cancel
  have hp0 : (((@Zlength Int) ((requirements_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((gains_now))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (ParallelPermutation requirements gains (requirements_now) (gains_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (increasing (requirements_now)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_now,gains_now,hp0,hp1,hp2,hp3,hsp state hh⟩

private noncomputable def canonical_sort_caves_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  “ (root <= (n - 1)) ”
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (requirements)) = n)) (PreH8 : (((@Zlength Int) (gains)) = n)) (PreH9 : (((@Zlength Int) (requirements_now)) = n)) (PreH10 : (((@Zlength Int) (gains_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= ((Z.quot n 2) - 1))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full req n requirements_now)
  ** (naive_C_Rules.Int64Array.full gain n gains_now)
|--
  “ (root <= (n - 1)) ”
)

theorem proof_of_sort_caves_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.sort_caves_partial_solve_wit_1_pure := by
  change canonical_sort_caves_partial_solve_wit_1_pure
  unfold canonical_sort_caves_partial_solve_wit_1_pure
  left
  intro requirements gains req gain n requirements_now gains_now root H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  have hquot:Z.quot n 2=n/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  change root ≤ n - 1
  omega

private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hentry:=H16.2.2 i (by omega)
  have hp0 : (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_safety_wit_5 := by
  change canonical_solver_safety_wit_5
  unfold canonical_solver_safety_wit_5
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hentry:=H17.2.2 i (by omega)
  have hp0 : ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_safety_wit_6 := by
  change canonical_solver_safety_wit_6
  unfold canonical_solver_safety_wit_6
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hentry:=H17.2.2 i (by omega)
  have hp0 : ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
|--
  EX requirements_sorted : (List Int), EX gains_sorted : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000001) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (gains_sorted))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted) ” &&
  “ (CaveSummaryBounds requirements_sorted gains_sorted) ” &&
  “ (GreedyNeed requirements_sorted gains_sorted (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_after gains_after (0 : Int) (0 : Int)) ” &&
  “ (CaveSummaryBounds requirements_after gains_after) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_after gains_after) ” &&
  “ (CaveInputBounds caves) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (gains_after))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro caves requirements gains req gain n requirements_after gains_after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hinput:CaveInputBounds caves:=by
    refine ⟨⟨by omega,by omega⟩,?_,H8,H9⟩
    intro k hk
    rw[←Znth_indep caves k __default [] hk]
    exact H7 k (by omega)
  have hsorted:SortedCaveSummaries caves requirements gains requirements_after gains_after:=⟨H13,H3,H4⟩
  have hbounds:=summary_bounds caves requirements gains requirements_after gains_after hinput H13 H3 (by omega)
  have hneed:=greedy_init requirements_after gains_after
  have hsp :
    (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_after))
  ** (naive_C_Rules.Int64Array.full gain n (gains_after)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (n = ((@Zlength (List Int)) (caves))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((requirements_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((gains_after))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((0 : Int) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : ((0 : Int) <= 1000000001) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) ((gains_after)))))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (CaveInputBounds caves) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (SortedCaveSummaries caves requirements gains (requirements_after) (gains_after)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (CaveSummaryBounds (requirements_after) (gains_after)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (GreedyNeed (requirements_after) (gains_after) (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_after,gains_after,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
|--
  EX requirements_sorted_2 : (List Int), EX gains_sorted_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ” &&
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted_2))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2) ” &&
  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2) ” &&
  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained)) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_sorted_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted_2)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained)) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted))))) ” &&
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hentry:=H17.2.2 i (by omega)
  have hstep:=sum_prefix_step gains_sorted i (by omega)
  have hbound:=sum_prefix_bounds requirements_sorted gains_sorted H17 (i+1)
  change AUXLib.sum (sublist 0 (i+1) gains_sorted)=AUXLib.sum (sublist 0 i gains_sorted)+Znth i gains_sorted 0 at hstep
  change 0≤AUXLib.sum (sublist 0 (i+1) gains_sorted) ∧ AUXLib.sum (sublist 0 (i+1) gains_sorted)≤100000 at hbound
  have hneed:=greedy_raise requirements_sorted gains_sorted i need gained (by omega) H14 H18 H1
  have hsp :
    (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_sorted))
  ** (naive_C_Rules.Int64Array.full gain n (gains_sorted)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (n = ((@Zlength (List Int)) (caves))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((requirements_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((gains_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : ((0 : Int) <= ((Znth i requirements_sorted (0 : Int)) - gained)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) ((gains_sorted)))))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (CaveInputBounds caves) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (SortedCaveSummaries caves requirements gains (requirements_sorted) (gains_sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (CaveSummaryBounds (requirements_sorted) (gains_sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (GreedyNeed (requirements_sorted) (gains_sorted) (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_sorted,gains_sorted,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
|--
  EX requirements_sorted_2 : (List Int), EX gains_sorted_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted_2))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2) ” &&
  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2) ” &&
  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1) need) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_sorted_2)
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted_2)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1) need) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted))))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  have hentry:=H17.2.2 i (by omega)
  have hstep:=sum_prefix_step gains_sorted i (by omega)
  have hbound:=sum_prefix_bounds requirements_sorted gains_sorted H17 (i+1)
  change AUXLib.sum (sublist 0 (i+1) gains_sorted)=AUXLib.sum (sublist 0 i gains_sorted)+Znth i gains_sorted 0 at hstep
  change 0≤AUXLib.sum (sublist 0 (i+1) gains_sorted) ∧ AUXLib.sum (sublist 0 (i+1) gains_sorted)≤100000 at hbound
  have hneed:=greedy_keep requirements_sorted gains_sorted i need gained H14 H18 H1
  have hsp :
    (naive_C_Rules.Int64Array.full gain n gains_sorted)
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_sorted))
  ** (naive_C_Rules.Int64Array.full gain n (gains_sorted)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (n = ((@Zlength (List Int)) (caves))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp3 : (((@Zlength Int) ((requirements_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp4 : (((@Zlength Int) ((gains_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp5 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp6 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp7 : ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp8 : ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp9 : ((0 : Int) <= need) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp10 : (need <= 1000000001) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp11 : ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) ((gains_sorted)))))) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp12 : (CaveInputBounds caves) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp13 : (SortedCaveSummaries caves requirements gains (requirements_sorted) (gains_sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp14 : (CaveSummaryBounds (requirements_sorted) (gains_sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp15 : (GreedyNeed (requirements_sorted) (gains_sorted) (i + 1) need) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_sorted,gains_sorted,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((( &( "gained" ) )) # Int64 |-> (gained))
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) ” &&
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ”
  &&  (naive_C_Rules.Int64Array.full req n requirements_after)
  ** (naive_C_Rules.Int64Array.full gain n gains_after)
  ** ((( &( "gained" ) )) # Int64 |->_)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro caves requirements gains req gain n requirements_sorted gains_sorted i gained need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have he:i=Zlength caves:=by omega
  have hspec:=greedy_spec caves requirements gains requirements_sorted gains_sorted need H14 H15 H16
    (by simpa only[he] using H17)
  have hsp :
    ((( &( "gained" ) )) # Int64 |-> (gained))
  ** (naive_C_Rules.Int64Array.full req n requirements_sorted)
  ** (naive_C_Rules.Int64Array.full gain n gains_sorted)
    |-- (naive_C_Rules.Int64Array.full req n (requirements_sorted))
  ** (naive_C_Rules.Int64Array.full gain n (gains_sorted))
  ** ((( &( "gained" ) )) # Int64 |->_) := by
    sep_apply (naive_C_Rules.store_int64_undef_store_int64 (&("gained")) gained)
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp1 : (((@Zlength Int) ((requirements_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  have hp2 : (((@Zlength Int) ((gains_sorted))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[swap_length,Int.add_sub_cancel,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hquot,Int.sub_add_cancel,INT_MAX,INT_MIN];first | assumption | omega) | (solve | simp only[hchildexpr];assumption) | exact List.Perm.refl _
  exact ⟨requirements_sorted,gains_sorted,hp0,hp1,hp2,hsp state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_proof_manual
